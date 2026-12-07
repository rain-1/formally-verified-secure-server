mod connection;
mod connection_events;
mod core;
mod credential;
mod linux;
mod pqc;
mod sandbox;
mod server_loop;
mod site;
mod socket_io;
mod tls_input;

use std::env;
use std::fs::File;
use std::io::{self, Read};
use std::net::Ipv4Addr;
use std::os::fd::OwnedFd;
use std::path::PathBuf;

use crate::connection::ConnectionSocket;
use crate::connection_events::{clock_now, AcceptedSocket, Interest, LISTENER, POLL_BATCH_CAP};
use crate::core::{Credentials, Secret, MAX_CHAIN, MAX_PLAINTEXT};
use crate::server_loop::{PositionedServerObservation, ServerIo, ServerLoop};
use site::{Site, SiteObservation};

struct Settings {
    root: PathBuf,
    bind: Ipv4Addr,
    port: u16,
    credentials: Option<(PathBuf, PathBuf)>,
    hybrid_required: bool,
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
        let mut hybrid_required = false;
        let mut args = env::args_os().skip(1);
        while let Some(flag) = args.next() {
            if flag == "--tls-require-hybrid" {
                hybrid_required = true;
                continue;
            }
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
        if hybrid_required && credentials.is_none() {
            return Err(invalid_arg("--tls-require-hybrid requires TLS credentials"));
        }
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
            hybrid_required,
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

struct LinuxServer<'a> {
    listener: &'a OwnedFd,
    poller: &'a linux::Poller,
}

impl ServerIo for LinuxServer<'_> {
    type Socket = File;
    type Event = libc::epoll_event;

    fn stopping(&self) -> bool {
        linux::stopping()
    }

    fn wait(&self, storage: &mut [Self::Event; POLL_BATCH_CAP]) -> io::Result<usize> {
        self.poller.wait(storage).map(|ready| ready.len())
    }

    fn notice(event: &Self::Event) -> (u64, u32) {
        (event.u64, event.events)
    }

    fn accept(&self) -> io::Result<AcceptedSocket<Self::Socket>> {
        linux::accept(self.listener)
    }

    fn register(&self, socket: &Self::Socket, id: u64, interest: Interest) -> io::Result<()> {
        self.poller.add(socket, id, linux::socket_events(interest))
    }

    fn modify(&self, socket: &Self::Socket, id: u64, interest: Interest) -> io::Result<()> {
        self.poller.modify(socket, id, linux::socket_events(interest))
    }
}

#[allow(dead_code)] // A caller recording the run can inspect both observation streams.
enum RunObservation<'a> {
    Site(SiteObservation<'a>),
    Server(PositionedServerObservation<'a, libc::epoll_event>),
}

fn run(settings: Settings, mut observe: impl FnMut(RunObservation<'_>)) -> io::Result<()> {
    let mut credentials = settings.credentials.map(load_credentials).transpose()?;
    if let Some(credentials) = &mut credentials {
        if settings.hybrid_required {
            credentials.require_hybrid();
        }
        let suites = if credentials.aes_ok() {
            "AES-128-GCM and ChaCha20-Poly1305"
        } else {
            "ChaCha20-Poly1305"
        };
        let group = if settings.hybrid_required { "X25519MLKEM768" } else { "X25519" };
        eprintln!("TLS 1.3 enabled ({group}, {suites})");
    }
    let site = Site::load_observed(&settings.root, |event| observe(RunObservation::Site(event)))?;
    let (table, blob) = site.as_parts();
    eprintln!("loaded {} files, {} bytes", table.len() / 4, blob.len());

    let listener = linux::listener(settings.bind, settings.port)?;
    let poller = linux::Poller::new()?;
    poller.add(&listener, LISTENER, libc::EPOLLIN as u32)?;
    let server = ServerLoop::new();
    let mut events = [libc::epoll_event { events: 0, u64: 0 }; POLL_BATCH_CAP];
    let mut scratch = Secret([0; MAX_PLAINTEXT]);
    linux::install_signals()?;
    if let Some((uid, gid)) = settings.ids {
        linux::drop_privileges(uid, gid)?;
    }
    clock_now();
    sandbox::enter()?;
    eprintln!("listening on {}:{}", settings.bind, settings.port);

    server.run(
        &LinuxServer {
            listener: &listener,
            poller: &poller,
        },
        &site,
        credentials.as_ref(),
        &mut events,
        &mut scratch.0,
        |position, event| {
            observe(RunObservation::Server(PositionedServerObservation {
                position,
                event,
            }))
        },
    )
}

fn main() {
    let settings = match Settings::parse() {
        Ok(settings) => settings,
        Err(err) => {
            eprintln!("{err}\nusage: server --root DIR [--port N] [--bind ADDR] [--uid N --gid N] [--tls-chain FILE --tls-key FILE [--tls-require-hybrid]]");
            linux::exit(2);
        }
    };
    match run(settings, |_| {}) {
        Ok(()) => linux::exit(0),
        Err(err) => {
            eprintln!("server: {err}");
            linux::exit(1);
        }
    }
}
