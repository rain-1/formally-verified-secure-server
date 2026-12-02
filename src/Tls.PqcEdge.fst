module Tls.PqcEdge

(* The configuration grammar covers the dedicated HAProxy profile shipped here.
   An unrecognized directive or extra listener falls outside this model. *)
type profile = {
  min_version: string;
  max_version: string;
  groups: string;
  tickets: string;
  cache_size: string;
}

let loopback_host = "127.0.0.1"
let origin_port = "8443"
let origin_endpoint = loopback_host ^ ":" ^ origin_port

let profile_tokens (p:profile) : list (list string) =
    [["global"];
     ["log"; "stdout"; "format"; "raw"; "local0"];
     ["user"; "haproxy"];
     ["group"; "haproxy"];
     ["maxconn"; "4096"];
     ["tune.ssl.cachesize"; p.cache_size];
     ["ssl-default-bind-options"; "ssl-min-ver"; p.min_version; "ssl-max-ver"; p.max_version; p.tickets];
     ["ssl-default-bind-curves"; p.groups];
     ["ssl-default-bind-ciphers"; "DEFAULT:@SECLEVEL=3"];
     ["ssl-default-bind-sigalgs";
       "mldsa44:mldsa65:mldsa87:ecdsa_secp384r1_sha384:rsa_pss_rsae_sha256:rsa_pss_rsae_sha384:rsa_pss_rsae_sha512:rsa_pss_pss_sha256:rsa_pss_pss_sha384:rsa_pss_pss_sha512:rsa_pkcs1_sha256:rsa_pkcs1_sha384:rsa_pkcs1_sha512"];
     ["defaults"];
     ["mode"; "tcp"];
     ["log"; "global"];
     ["timeout"; "connect"; "3s"];
     ["timeout"; "client"; "15s"];
     ["timeout"; "server"; "15s"];
     ["frontend"; "public_https"];
     ["bind"; "0.0.0.0:443"; "ssl"; "crt"; "/etc/secure-web-server/edge.pem"; "alpn"; "http/1.1"];
     ["log-format"; "\"%ci:%cp"; "%ft"; "%b/%s"; "%B"; "%ts"; "tls=%[ssl_fc_protocol]"; "group=%[ssl_fc_curve]\""];
     ["default_backend"; "local_origin"];
     ["backend"; "local_origin"];
     ["server"; "origin"; origin_endpoint; "ssl";
       "ssl-min-ver"; "TLSv1.3"; "ssl-max-ver"; "TLSv1.3"; "curves"; "X25519";
       "ciphersuites"; "TLS_CHACHA20_POLY1305_SHA256:TLS_AES_128_GCM_SHA256";
       "verify"; "required"; "ca-file"; "/etc/secure-web-server/origin-ca.pem";
       "verifyhost"; "origin.secure-web-server.internal"]]

let expected_profile : profile = {
  min_version = "TLSv1.3";
  max_version = "TLSv1.3";
  groups = "X25519MLKEM768";
  tickets = "no-tls-tickets";
  cache_size = "0";
}

let read_profile (lines:list (list string)) : option profile =
  if lines = profile_tokens expected_profile then Some expected_profile else None

let origin_drop_in_tokens : list (list string) =
  [["[Service]"];
   ["ExecStart="];
   ["ExecStart=/usr/local/bin/server-static"; "--root"; "/srv/www";
     "--port"; origin_port; "--bind"; loopback_host;
     "--tls-chain"; "/etc/secure-web-server/chain.bin";
     "--tls-key"; "/etc/secure-web-server/key.bin";
     "--uid"; "65534"; "--gid"; "65534"];
   ["CapabilityBoundingSet=~CAP_NET_BIND_SERVICE"];
   ["AmbientCapabilities=~CAP_NET_BIND_SERVICE"]]

let backend_address (edge:list (list string)) : option string =
  match read_profile edge with
  | None -> None
  | Some _ -> Some origin_endpoint

let origin_tls_address (drop_in:list (list string)) : option string =
  if drop_in = origin_drop_in_tokens then Some origin_endpoint else None

(* The sole backend and the replacement TLS command specify the same loopback
   address. Systemd applies the reset before installing the new command. *)
let origin_matches_backend (edge drop_in:list (list string))
    (edge_loaded:(proof:unit{read_profile edge == Some expected_profile}))
    (origin_loaded:(proof:unit{drop_in == origin_drop_in_tokens}))
  : Lemma (backend_address edge == origin_tls_address drop_in /\
           origin_tls_address drop_in == Some "127.0.0.1:8443") =
  assert_norm (origin_endpoint == "127.0.0.1:8443")

type exchange =
  | Full of string
  | Resumed
  | EarlyData

(* This is a policy filter on candidate outcomes. HAProxy and OpenSSL are
   responsible for enforcing it and for the TLS handshake itself. *)
let permitted (p:profile) (version:string) (candidate:exchange) : bool =
  let version_allowed = p.min_version = p.max_version && version = p.min_version in
  version_allowed &&
  (match candidate with
   | Full group -> group = p.groups
   | Resumed -> p.tickets <> "no-tls-tickets" || p.cache_size <> "0"
   | EarlyData -> false)

let permitted_on_config (lines:list (list string)) (version:string) (candidate:exchange) : bool =
  match read_profile lines with
  | Some p -> permitted p version candidate
  | None -> false

let public_exchange_requires_hybrid (lines:list (list string))
    (loaded:(proof:unit{read_profile lines == Some expected_profile}))
    (version:string) (candidate:exchange)
  : Lemma (permitted_on_config lines version candidate <==>
      (version == "TLSv1.3" /\ candidate == Full "X25519MLKEM768")) =
  match candidate with
  | Full _ | Resumed | EarlyData -> ()
