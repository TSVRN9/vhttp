//! What the tests that start the shipped binary share.
use std::net::UdpSocket;
use std::sync::atomic::{AtomicU32, Ordering};

/// A port on `host` that no socket holds, for a server that binds it later. It lies below the range the kernel gives a
/// socket bound to port 0: a port of that range could go to another test's client before the server binds it
/// (docs/rca/2026-12-22-test-port-race.md). No two calls in one process give the same port.
pub fn port_for(host: &str) -> u16 {
    static NEXT: AtomicU32 = AtomicU32::new(0);
    const LOW: u32 = 10_000;
    let range = std::fs::read_to_string("/proc/sys/net/ipv4/ip_local_port_range").unwrap();
    let first: u32 = range.split_whitespace().next().unwrap().parse().unwrap();
    assert!(first >= LOW + 1000, "no room for the tests' ports below the ephemeral range, which starts at {first}");
    let n = first - LOW;
    for _ in 0..n {
        // another process of these tests starts elsewhere in the range
        let k = std::process::id().wrapping_mul(16).wrapping_add(NEXT.fetch_add(1, Ordering::Relaxed));
        let port = (LOW + k % n) as u16;
        if UdpSocket::bind(format!("{host}:{port}")).is_ok() {
            return port;
        }
    }
    panic!("no free port on {host}");
}
