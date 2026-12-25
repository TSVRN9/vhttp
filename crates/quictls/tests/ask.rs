//! Row mem-crypto-table: what the glue reports for calls that take no `Budget` (`keys::A_INITIAL`, nothing for the packet keys, the
//! datagram's length for `initial_dcid`), against the bytes each call asks a counting allocator for. Verus does not see their buffers.
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use quictls::keys::*;

struct Counting;

thread_local! {
    static ASKED: Cell<Option<usize>> = const { Cell::new(None) };
}

fn note(n: usize) {
    let _ = ASKED.try_with(|a| a.set(a.get().map(|x| x + n)));
}

unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        note(l.size());
        System.alloc(l)
    }
    unsafe fn alloc_zeroed(&self, l: Layout) -> *mut u8 {
        note(l.size());
        System.alloc_zeroed(l)
    }
    unsafe fn realloc(&self, p: *mut u8, l: Layout, n: usize) -> *mut u8 {
        note(n);
        System.realloc(p, l, n)
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        System.dealloc(p, l)
    }
}

#[global_allocator]
static ALLOC: Counting = Counting;

/// The bytes `f` asks for, freed before its end or not.
fn asked<R>(f: impl FnOnce() -> R) -> usize {
    ASKED.with(|a| a.set(Some(0)));
    let r = f();
    let n = ASKED.with(|a| a.replace(None)).unwrap();
    drop(r);
    n
}

#[test]
fn keys_ask() {
    let k = [7u8; 32];
    assert_eq!(asked(|| packet_keys_w(&k)), 0);
    assert_eq!(asked(|| tls::label_block::label_1(&k, &LABEL_QUIC_KU, 32)), 0);
    for n in [0usize, 8, 20] {
        assert_eq!(asked(|| initial_keys_w(&vec![9u8; n][..])) - n, A_INITIAL);
    }
}

/// An Initial with connection IDs of `c` bytes and a token of `t`, then `rest` bytes.
fn initial(c: usize, t: usize, rest: usize) -> Vec<u8> {
    let mut d = vec![0xc0, 0, 0, 0, 1, c as u8];
    d.extend(vec![1; c]);
    d.push(c as u8);
    d.extend(vec![2; c]);
    d.extend([0x40 | (t >> 8) as u8, t as u8]);
    d.extend(vec![3; t]);
    d.extend([0x40 | (rest >> 8) as u8, rest as u8]);
    d.extend(vec![4; rest]);
    d
}

#[test]
fn initial_dcid_asks() {
    for (c, t, rest) in [(0, 0, 1100), (20, 0, 1100), (20, 1100, 40), (8, 64, 1100)] {
        let d = initial(c, t, rest);
        let mut some = false;
        let n = asked(|| some = quic::header::initial_dcid(&d).0.is_some());
        assert!(some);
        assert_eq!(n, 2 * c + t);
        assert!(n <= d.len());
    }
}
