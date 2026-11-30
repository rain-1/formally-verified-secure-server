mod connection;
mod connection_events;
mod core;
mod credential;
mod linux;
mod sandbox;
mod site;
mod socket_io;
mod tls_input;

use std::env;
use std::fs::File;
use std::io::{self, Read};
use std::net::Ipv4Addr;
use std::path::PathBuf;
use std::time::Instant;
use std::{collections::HashMap, os::fd::OwnedFd};

use crate::connection::{Connection, ConnectionSocket};
use crate::connection_events::{admit_socket, dispatch_live_socket, sweep_due, MAX_CONNECTIONS};
use crate::core::{Credentials, Secret, MAX_CHAIN, MAX_PLAINTEXT};
use site::Site;

const LISTENER: u64 = 0;

struct Settings {
    root: PathBuf,
    bind: Ipv4Addr,
    port: u16,
    credentials: Option<(PathBuf, PathBuf)>,
    ids: Option<(u32, u32)>,
}

fn invalid_arg(message: &str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidInput, message.to_owned())
}

impl Settings {
    fn parse() -> io::Result<Self> {
        let mut root = None;
        let mut bind = Ipv4Addr::UNSPECIFIED;
        let mut port = 8080;
        let mut cert = None;
        let mut key = None;
        let mut uid = None;
        let mut gid = None;
        let mut args = env::args_os().skip(1);
        while let Some(flag) = args.next() {
            let value = args
                .next()
                .ok_or_else(|| invalid_arg("missing option value"))?;
            match flag.to_str() {
                Some("--root") => root = Some(value.into()),
                Some("--bind") => {
                    bind = value
                        .to_string_lossy()
                        .parse()
                        .map_err(|_| invalid_arg("bad --bind"))?
                }
                Some("--port") => {
                    port = value
                        .to_string_lossy()
                        .parse()
                        .map_err(|_| invalid_arg("bad --port"))?
                }
                Some("--uid") => {
                    uid = Some(
                        value
                            .to_string_lossy()
                            .parse()
                            .map_err(|_| invalid_arg("bad --uid"))?,
                    )
                }
                Some("--gid") => {
                    gid = Some(
                        value
                            .to_string_lossy()
                            .parse()
                            .map_err(|_| invalid_arg("bad --gid"))?,
                    )
                }
                Some("--tls-chain") => cert = Some(value.into()),
                Some("--tls-key") => key = Some(value.into()),
                _ => return Err(invalid_arg("unknown option")),
            }
        }
        let credentials = match (cert, key) {
            (Some(cert), Some(key)) => Some((cert, key)),
            (None, None) => None,
            _ => return Err(invalid_arg("--tls-chain and --tls-key go together")),
        };
        let ids = match (uid, gid) {
            (Some(0), _) | (_, Some(0)) => return Err(invalid_arg("refusing uid/gid 0")),
            (Some(uid), Some(gid)) => Some((uid, gid)),
            (None, None) => None,
            _ => return Err(invalid_arg("--uid and --gid go together")),
        };
        Ok(Self {
            root: root.ok_or_else(|| invalid_arg("--root required"))?,
            bind,
            port,
            credentials,
            ids,
        })
    }
}

fn load_credentials((chain, key): (PathBuf, PathBuf)) -> io::Result<Credentials> {
    let mut bytes = Vec::new();
    File::open(chain)?
        .take((MAX_CHAIN + 1) as u64)
        .read_to_end(&mut bytes)?;
    let mut secret = Box::new(Secret([0; 32]));
    let mut key = File::open(key)?;
    key.read_exact(&mut secret.0)?;
    let mut extra = Secret([0; 1]);
    if key.read(&mut extra.0)? != 0 {
        return Err(invalid_arg("TLS key must be a 32-byte P-256 scalar"));
    }
    Credentials::new(bytes, secret)
}

impl ConnectionSocket for File {
    fn half_close(&self) -> io::Result<()> {
        linux::half_close(self)
    }
}

fn accept_ready<'cred>(
    listener: &OwnedFd,
    poller: &linux::Poller,
    conns: &mut HashMap<u64, Box<Connection<'cred, File>>>,
    next: &mut u64,
    credentials: Option<&'cred Credentials>,
) -> io::Result<()> {
    for _ in 0..128 {
        let socket = match linux::accept(listener) {
            Ok(Some(socket)) => socket,
            Ok(None) => break,
            // A full descriptor table or a client abort is transient.
            Err(err)
                if matches!(
                    err.raw_os_error(),
                    Some(libc::EMFILE | libc::ENFILE | libc::ECONNABORTED)
                ) =>
            {
                break
            }
            Err(err) => return Err(err),
        };
        if let Some((id, connection)) = admit_socket(
            socket,
            conns.len(),
            next,
            |socket, id, interest| poller.add(socket, id, linux::socket_events(interest)),
            |socket| Box::new(Connection::new(socket, credentials)),
        )? {
            conns.insert(id, connection);
        }
    }
    Ok(())
}

fn run(settings: Settings) -> io::Result<()> {
    let credentials = settings.credentials.map(load_credentials).transpose()?;
    if let Some(credentials) = &credentials {
        let suites = if credentials.aes_ok() {
            "AES-128-GCM and ChaCha20-Poly1305"
        } else {
            "ChaCha20-Poly1305"
        };
        eprintln!("TLS 1.3 enabled ({suites})");
    }
    let site = Site::load(&settings.root)?;
    let (table, blob) = site.as_parts();
    eprintln!("loaded {} files, {} bytes", table.len() / 4, blob.len());

    let listener = linux::listener(settings.bind, settings.port)?;
    let poller = linux::Poller::new()?;
    poller.add(&listener, LISTENER, libc::EPOLLIN as u32)?;
    let mut conns = HashMap::with_capacity(MAX_CONNECTIONS);
    let mut events = [libc::epoll_event { events: 0, u64: 0 }; 128];
    let mut next = 1;
    let mut scratch = Secret([0; MAX_PLAINTEXT]);
    linux::install_signals()?;
    if let Some((uid, gid)) = settings.ids {
        linux::drop_privileges(uid, gid)?;
    }
    sandbox::enter()?;
    eprintln!("listening on {}:{}", settings.bind, settings.port);

    let mut swept = Instant::now();
    while !linux::stopping() {
        let n = poller.wait(&mut events)?;
        for event in &events[..n] {
            let id = event.u64;
            if id == LISTENER {
                accept_ready(
                    &listener,
                    &poller,
                    &mut conns,
                    &mut next,
                    credentials.as_ref(),
                )?;
                continue;
            }
            let _ = dispatch_live_socket(&mut conns, id, |conn| {
                conn.dispatch(
                    linux::socket_ready(event.events),
                    &site,
                    &mut scratch.0,
                    |socket, interest| poller.modify(socket, id, linux::socket_events(interest)),
                )
            });
        }
        let now = Instant::now();
        if sweep_due(now.duration_since(swept)) {
            swept = now;
            conns.retain(|_, conn| conn.live_at(now));
        }
    }
    Ok(())
}

fn main() {
    let settings = match Settings::parse() {
        Ok(settings) => settings,
        Err(err) => {
            eprintln!("{err}\nusage: server --root DIR [--port N] [--bind ADDR] [--uid N --gid N] [--tls-chain FILE --tls-key FILE]");
            linux::exit(2);
        }
    };
    match run(settings) {
        Ok(()) => linux::exit(0),
        Err(err) => {
            eprintln!("server: {err}");
            linux::exit(1);
        }
    }
}
