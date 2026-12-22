//! The verified runtime on this kernel, over the executable's own glue.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[path = "../src/glue.rs"]
mod glue;
use core::alloc::{GlobalAlloc, Layout};
use glue::{Asm, Heap};
use rt::sys::*;
use vstd::prelude::Tracked;

macro_rules! t { () => { Tracked::<&mut Kern<Asm>>::assume_new() } }

#[test]
fn files() {
    let me = concat!(env!("CARGO_MANIFEST_DIR"), "/src/sys.rs");
    assert_eq!(read_file::<Asm>(me.as_bytes(), t!()).unwrap(), std::fs::read(me).unwrap());
    assert!(read_file::<Asm>(b"/nonexistent", t!()).is_none() && read_file::<Asm>(b"/", t!()).is_none() && read_file::<Asm>(b"/etc\0x", t!()).is_none());
}

#[test]
fn random_and_clock() {
    let (mut a, mut b) = ([0u8; 700], [0u8; 700]);
    random::<Asm>(&mut a, t!());
    random::<Asm>(&mut b, t!());
    assert_ne!(a, b);
    let t = clock_us::<Asm>(t!());
    let now = std::time::Duration::from_micros(clock_us::<Asm>(t!()) - t);
    assert!(t > 0 && now.as_secs() < 5);
}

#[test]
fn udp_both_ways() {
    use rt::sockaddr::{of_addr, to_addr, MAX};
    let (any, n) = of_addr(&[4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xff, 0xff, 127, 0, 0, 1, 0, 0]);
    let s = udp::<Asm>(&any[..n], t!()).unwrap();
    assert!(set_int::<Asm>(s, 0, 10, 3, t!()) && set_timeout::<Asm>(s, 1000, t!()));
    let (mut buf, mut sa) = ([0u8; 64], [0u8; MAX]);
    assert_eq!(recv::<Asm>(s, &mut buf, &mut sa, t!()), None);
    let peer = std::net::UdpSocket::bind("127.0.0.1:0").unwrap();
    let port = peer.local_addr().unwrap().port().to_be_bytes();
    let to = of_addr(&[4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xff, 0xff, 127, 0, 0, 1, port[0], port[1]]);
    assert_eq!(send::<Asm>(s, b"ping", &to.0[..to.1], t!()), 4);
    let (k, from) = peer.recv_from(&mut buf).unwrap();
    assert_eq!(&buf[..k], b"ping");
    peer.send_to(b"pong!", from).unwrap();
    let (k, l) = recv::<Asm>(s, &mut buf, &mut sa, t!()).unwrap();
    assert_eq!((&buf[..k], &to_addr(&sa[..l]).unwrap()[13..]), (&b"pong!"[..], &[127, 0, 0, 1, port[0], port[1]][..]));
    close::<Asm>(s, t!());
    assert!(udp::<Asm>(&[1; 16], t!()).is_err());
}

extern "C" {
    static mut rt_recs: [u64; 512];
}

/// Random requests: live blocks are aligned and disjoint, keep their bytes, and `realloc` keeps the common prefix.
#[test]
fn blocks() {
    rt::alloc::init::<Asm>(&raw mut rt_recs, Tracked::assume_new(), Tracked::assume_new());
    let h = Heap;
    let mut x = 88172645463325252u64;
    let mut rnd = move |n: u64| {
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        x % n
    };
    let mut live: Vec<(*mut u8, Layout, u8)> = Vec::new();
    for i in 0..200_000u64 {
        let tag = i as u8;
        if live.len() < 300 && rnd(5) < 3 {
            let top = 1 << rnd(14);
            let l = Layout::from_size_align(1 + rnd(top) as usize, 1 << rnd(8)).unwrap();
            let p = unsafe { h.alloc(l) };
            assert!(!p.is_null() && p as usize % l.align() == 0);
            for (q, m, _) in &live {
                assert!(p as usize + l.size() <= *q as usize || *q as usize + m.size() <= p as usize);
            }
            unsafe { p.write_bytes(tag, l.size()) };
            live.push((p, l, tag));
        } else if !live.is_empty() {
            let k = rnd(live.len() as u64) as usize;
            let (p, l, t) = live.swap_remove(k);
            assert!(unsafe { core::slice::from_raw_parts(p, l.size()) }.iter().all(|b| *b == t));
            if rnd(3) == 0 {
                let n = 1 + rnd(9000) as usize;
                let q = unsafe { h.realloc(p, l, n) };
                assert!(unsafe { core::slice::from_raw_parts(q, n.min(l.size())) }.iter().all(|b| *b == t));
                unsafe { q.write_bytes(t, n) };
                live.push((q, Layout::from_size_align(n, l.align()).unwrap(), t));
            } else {
                unsafe { h.dealloc(p, l) };
            }
        }
    }
    assert!(unsafe { h.alloc(Layout::from_size_align(1 << 60, 1).unwrap()) }.is_null());
}

#[test]
fn splits() {
    let s = |b: &[u8]| rt::start::split(b);
    assert_eq!(s(b"os\0--cert\0\0x\0"), [b"--cert".to_vec(), vec![], b"x".to_vec()]);
    assert!(s(b"").is_empty() && s(b"os\0").is_empty() && s(b"os\0a").is_empty());
}
