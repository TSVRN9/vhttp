//! `OsIo::recv`'s three waits: a deadline already passed (the shell's poll while a backlog waits, `shell::fair`), one to
//! come, and a datagram there already.
use os::OsIo;
use shell::io::Io;
use shell::theorem::MAX_RECV;
use std::net::{SocketAddr, UdpSocket};
use std::time::{Duration, Instant};

#[test]
fn a_passed_deadline_does_not_wait() {
    let free = UdpSocket::bind("127.0.0.1:0").unwrap();
    let addr: SocketAddr = free.local_addr().unwrap();
    drop(free);
    let (mut io, _) = OsIo::bind(addr).unwrap();
    let mut buf = [0u8; MAX_RECV];
    let t = Instant::now();
    for _ in 0..200 {
        assert!(io.recv(&mut buf, Some(0)).is_none());
    }
    // 200 waits of the shortest socket timeout would take 200 scheduler ticks, at least 200 ms
    assert!(t.elapsed() < Duration::from_millis(150), "{:?}", t.elapsed());
    // a deadline to come is still waited for after a poll
    let t = Instant::now();
    let until = io.clock() + 30_000;
    assert!(io.recv(&mut buf, Some(until)).is_none());
    assert!(t.elapsed() >= Duration::from_millis(25), "{:?}", t.elapsed());
    // and both take a datagram that is there
    let peer = UdpSocket::bind("127.0.0.1:0").unwrap();
    for until in [Some(0), None] {
        peer.send_to(b"hello", addr).unwrap();
        std::thread::sleep(Duration::from_millis(5));
        let (n, _) = io.recv(&mut buf, until).unwrap();
        assert_eq!(&buf[..n], b"hello");
    }
}
