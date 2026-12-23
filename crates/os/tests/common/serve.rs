//! The shipped binary, started on a port of its own.
use std::net::UdpSocket;
use std::process::{Child, Command, Stdio};
use std::time::Duration;

const DATA: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/data/");

/// The polls a server gets to bind its port or exit.
const POLLS: u32 = 12_000;

/// The running server and its port; killed when dropped.
pub struct Server(pub Child, pub u16);

impl Drop for Server {
    fn drop(&mut self) {
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

/// A server on `host`, which holds its port.
pub fn serve(host: &str) -> Server {
    serve_by(|| Command::new(env!("CARGO_BIN_EXE_os")), host)
}

/// The same, started by `cmd`, which is given the server's arguments. A port found free may be another socket's by the time the
/// server binds it (a test beside this one: docs/rca/2026-12-23-test-port-race.md); the server then exits, and another port is tried.
pub fn serve_by(cmd: impl Fn() -> Command, host: &str) -> Server {
    for _ in 0..50 {
        let port = UdpSocket::bind(format!("{host}:0")).unwrap().local_addr().unwrap().port();
        let args = ["--cert", &format!("{DATA}cert.pem"), "--key", &format!("{DATA}key.pem"), &format!("{host}:{port}")];
        let mut s = Server(cmd().args(args).stderr(Stdio::inherit()).spawn().unwrap(), port);
        let mut polls = 0;
        while s.0.try_wait().unwrap().is_none() {
            assert!(polls < POLLS, "the server neither bound {host}:{port} nor exited in {POLLS} polls");
            polls += 1;
            if holds(s.0.id(), port) {
                return s;
            }
            std::thread::sleep(Duration::from_millis(5));
        }
        assert_eq!(s.0.wait().unwrap().code(), Some(1));
    }
    panic!("no port of 50 could be bound on {host}");
}

/// Process `pid` itself has a UDP socket bound to `port`: an answer from the port alone could be another server's.
fn holds(pid: u32, port: u16) -> bool {
    let Ok(fds) = std::fs::read_dir(format!("/proc/{pid}/fd")) else { return false };
    let own: Vec<String> = fds.flatten().filter_map(|f| Some(std::fs::read_link(f.path()).ok()?.to_str()?.to_string())).collect();
    ["udp", "udp6"].iter().filter_map(|t| std::fs::read_to_string(format!("/proc/net/{t}")).ok()).any(|t| {
        t.lines().skip(1).any(|l| {
            // sl local_address rem_address st queues tr:when retrnsmt uid timeout inode ..
            let c: Vec<&str> = l.split_whitespace().collect();
            c[1].ends_with(&format!(":{port:04X}")) && own.contains(&format!("socket:[{}]", c[9]))
        })
    })
}
