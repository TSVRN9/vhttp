//! The constants of tls::ask, against the bytes each call asks a counting allocator for. The fns make their buffers of a `Room`
//! of that size, so Verus holds them to it; this measures the shipped code.
mod common;

use common::*;
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use tls::ask::*;
use tls::config::{RsaKey, SigningKey};
use tls::schedule::*;
use tls::sign::sign_cv;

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
fn key_schedule_asks() {
    let (k, th) = ([7u8; 32], [9u8; 32]);
    // "c hs traffic" and "s hs traffic" are the longest labels: two calls at A_LABEL exactly, "derived" is 5 shorter, twice
    assert_eq!(asked(|| handshake_secrets(&k, &th, vstd::prelude::Tracked::assume_new())), A_HS_SECRETS - 10);
    assert_eq!(asked(|| app_secrets(&k, &th, vstd::prelude::Tracked::assume_new())), A_APP);
    assert_eq!(asked(|| master_secret(&k, vstd::prelude::Tracked::assume_new())), A_MASTER - 10);
    // "finished", with no context
    assert_eq!(asked(|| verify_data(&k, &th, vstd::prelude::Tracked::assume_new())), A_VERIFY - 2 * (4 + 32));
}

#[test]
fn signature_asks() {
    let (th, salt) = ([0x5a; 32], [3u8; 32]);
    let ec = SigningKey::EcdsaP256(ECDSA_D.to_vec());
    assert!(asked(|| sign_cv(&ec, &th, &salt, vstd::prelude::Tracked::assume_new())) <= 130 + 72);
    // the largest modulus rsa_key_wf admits; the sizes depend on its length alone, so any odd number of 4096 bits serves
    let mut big = rsa_key();
    big.n = vec![0xff; 512];
    big.d = vec![1; 512];
    let big = SigningKey::Rsa(RsaKey(big));
    assert_eq!(asked(|| sign_cv(&big, &th, &salt, vstd::prelude::Tracked::assume_new())), A_SIGN);
    let small = SigningKey::Rsa(RsaKey(rsa_key()));
    assert!(asked(|| sign_cv(&small, &th, &salt, vstd::prelude::Tracked::assume_new())) <= A_SIGN);
}

#[test]
fn parsers_ask() {
    let n = asked(|| (tls::ch_parser::ChParser::new(true, vstd::prelude::Tracked::assume_new()), tls::ch_parser::ChParser::new(false, vstd::prelude::Tracked::assume_new())));
    assert_eq!(n, A_PARSERS);
}
