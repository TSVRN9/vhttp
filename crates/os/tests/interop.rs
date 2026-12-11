//! Phase 4 exit: other HTTP/3 clients fetch the static response from the shipped binary (`os`, the verified
//! `Server<ShellUnits<..>>`; CUTOVER). Run with `--ignored`.
//! Both pass: curl 8.18.0 and quiche-client from cloudflare/quiche 0.30.0 (be47c50; build with
//! `cargo build --release --bin quiche-client`, then set `QUICHE_CLIENT` to it). Each test
//! skips without its client (curl with HTTP3, `QUICHE_CLIENT`), and panics instead if `INTEROP_STRICT` is set.
use std::net::UdpSocket;
use std::process::{Child, Command};

/// The shipped handler's body (`shell::handler::RESPONSE_BODY`).
const RESPONSE_BODY: &[u8] = shell::handler::RESPONSE_BODY;

/// The shipped binary, killed when the test ends.
struct Server(Child);

impl Drop for Server {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

/// Starts the shipped binary on a free loopback port and returns once it holds the port.
fn start() -> (Server, u16) {
    let port = UdpSocket::bind("127.0.0.1:0").unwrap().local_addr().unwrap().port();
    let data = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/data/");
    let child = Command::new(env!("CARGO_BIN_EXE_os"))
        .args(["--cert", &format!("{data}cert.pem"), "--key", &format!("{data}key.pem"), &format!("127.0.0.1:{port}")])
        .spawn()
        .unwrap();
    let mut s = Server(child);
    // hang guard only: the server holds the port once our own bind of it fails
    for _ in 0..1000 {
        if UdpSocket::bind(("127.0.0.1", port)).is_err() {
            return (s, port);
        }
        assert!(s.0.try_wait().unwrap().is_none(), "the server exited at startup");
        std::thread::sleep(std::time::Duration::from_millis(10));
    }
    panic!("the server did not bind 127.0.0.1:{port}");
}

fn curl_has_http3() -> bool {
    Command::new("curl").arg("--version").output().map_or(false, |o| String::from_utf8_lossy(&o.stdout).contains("HTTP3"))
}

/// `--max-time` is a hang guard only (an exchange takes under a second); the verdict is curl's exit status and the
/// response bytes the tests compare, never how long the exchange took.
fn curl(args: &[&str]) -> std::process::Output {
    Command::new("curl").args(["--http3-only", "-k", "-sS", "--max-time", "300"]).args(args).output().unwrap()
}

#[test]
#[ignore]
fn curl_fetches() {
    if !curl_has_http3() {
        assert!(std::env::var_os("INTEROP_STRICT").is_none(), "curl lacks HTTP3 with INTEROP_STRICT set");
        eprintln!("skipped: curl lacks HTTP3");
        return;
    }
    let (_srv, port) = start();
    let o = curl(&["-o", "-", "-w", "\n%{http_code} %{http_version}", &format!("https://127.0.0.1:{port}/")]);
    assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
    let mut want = RESPONSE_BODY.to_vec();
    want.extend_from_slice(b"\n200 3");
    assert_eq!(o.stdout, want);
}

/// Two requests, one connection (curl reuses it for the second URL).
#[test]
#[ignore]
fn curl_two_requests() {
    if !curl_has_http3() {
        assert!(std::env::var_os("INTEROP_STRICT").is_none(), "curl lacks HTTP3 with INTEROP_STRICT set");
        eprintln!("skipped: curl lacks HTTP3");
        return;
    }
    let (_srv, port) = start();
    let u = format!("https://127.0.0.1:{port}/");
    let o = curl(&["-o", "-", "-w", "\n%{http_code} %{http_version} %{num_connects}\n", &u, "-o", "-", "-w", "\n%{http_code} %{http_version} %{num_connects}\n", &u]);
    assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
    let body = String::from_utf8_lossy(RESPONSE_BODY);
    assert_eq!(String::from_utf8_lossy(&o.stdout), format!("{body}\n200 3 1\n{body}\n200 3 0\n"));
}

#[test]
#[ignore]
fn quiche_fetches() {
    let Ok(bin) = std::env::var("QUICHE_CLIENT") else {
        assert!(std::env::var_os("INTEROP_STRICT").is_none(), "QUICHE_CLIENT unset with INTEROP_STRICT set");
        eprintln!("skipped: QUICHE_CLIENT unset");
        return;
    };
    let (_srv, port) = start();
    let o = Command::new(bin).args(["--no-verify", &format!("https://127.0.0.1:{port}/")]).output().unwrap();
    assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
    assert_eq!(o.stdout, RESPONSE_BODY);
}
