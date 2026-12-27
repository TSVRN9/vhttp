//! The options of the socket start-up makes, as the kernel holds them.
use os::Os;
use shell::sys::Rec;

/// What the kernel holds for an option `start` set.
#[allow(unsafe_code)]
fn getsockopt(fd: i32, level: i32, name: i32) -> i32 {
    let (mut v, mut n) = (-1i32, 4 as libc::socklen_t);
    // SAFETY: `v` and `n` are live, and `n` is `v`'s size.
    assert_eq!(unsafe { libc::getsockopt(fd, level, name, (&raw mut v).cast(), &raw mut n) }, 0);
    v
}

fn started(at: &str) -> Option<i32> {
    let d = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/data/");
    let argv = ["--cert", &format!("{d}cert.pem"), "--key", &format!("{d}key.pem"), at].map(|s| s.as_bytes().to_vec());
    shell::host::start(&mut Rec::new(Os), &argv.to_vec(), &mut Vec::new(), vstd::prelude::Tracked::assume_new()).ok().map(|x| x.1)
}

#[test]
fn the_socket_has_its_options() {
    let v4 = started("127.0.0.1:0").unwrap();
    assert_eq!(getsockopt(v4, libc::IPPROTO_IP, libc::IP_MTU_DISCOVER), libc::IP_PMTUDISC_PROBE);
    assert_eq!(getsockopt(v4, libc::IPPROTO_IP, libc::IP_RECVERR), 0);
    assert_eq!(getsockopt(v4, libc::IPPROTO_IP, libc::IP_RECVTOS), 0);
    // the kernel doubles what it is asked for, for its own bookkeeping (socket(7))
    let max: i32 = std::fs::read_to_string("/proc/sys/net/core/rmem_max").unwrap().trim().parse().unwrap();
    assert_eq!(getsockopt(v4, libc::SOL_SOCKET, libc::SO_RCVBUF), 2 * shell::sys::RCVBUF.min(max));
    let Some(v6) = started("[::]:0") else {
        eprintln!("no IPv6 here: its half is skipped");
        return;
    };
    assert_eq!(getsockopt(v6, libc::IPPROTO_IP, libc::IP_MTU_DISCOVER), libc::IP_PMTUDISC_PROBE);
    assert_eq!(getsockopt(v6, libc::IPPROTO_IPV6, libc::IPV6_MTU_DISCOVER), libc::IPV6_PMTUDISC_PROBE);
    assert_eq!(getsockopt(v6, libc::IPPROTO_IPV6, libc::IPV6_DONTFRAG), 1);
    assert_eq!(getsockopt(v6, libc::IPPROTO_IPV6, libc::IPV6_V6ONLY), 0);
    assert_eq!(getsockopt(v6, libc::IPPROTO_IPV6, libc::IPV6_RECVERR), 0);
}
