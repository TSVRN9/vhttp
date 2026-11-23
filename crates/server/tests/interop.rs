//! Phase 4 exit: other HTTP/3 clients fetch the static response. Run with `--ignored`.
//! Both pass: curl 8.18.0 and quiche-client from cloudflare/quiche 0.30.0 (be47c50; build with
//! `cargo build --release --bin quiche-client`, then set `QUICHE_CLIENT` to it). Each test
//! skips without its client (curl with HTTP3, `QUICHE_CLIENT`), and panics instead if `INTEROP_STRICT` is set. `Conn::respond`'s stop-at-first-Busy path is untested by any external client.
use server::*;
use std::process::Command;

fn start() -> u16 {
    let cfg: &'static _ = Box::leak(Box::new(
        load_config(include_bytes!("data/cert.pem"), include_bytes!("data/key.pem"), vec![]).unwrap(),
    ));
    let sock = bind("127.0.0.1:0".parse().unwrap()).unwrap();
    let port = sock.local_addr().unwrap().port();
    std::thread::spawn(move || run(sock, cfg));
    port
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
    let port = start();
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
    let port = start();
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
    let port = start();
    let o = Command::new(bin).args(["--no-verify", &format!("https://127.0.0.1:{port}/")]).output().unwrap();
    assert!(o.status.success(), "{}", String::from_utf8_lossy(&o.stderr));
    assert_eq!(o.stdout, RESPONSE_BODY);
}
