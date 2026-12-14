//! The budgeted frags and CRYPTO twins (FD-7 T17, L-QB) store and read like the ghost-cost fns. In plain Rust the
//! budget is erased, so a test passes `Tracked::assume_new()` (tests are sanity checks and carry no claim, rule 10).
use byteq::capvec::CapVec;
use quic::crypto_stream::CryptoStream;
use quic::frags::Frags;
use vstd::prelude::*;

#[test]
fn frags_twins_agree_with_the_old_fns() {
    let mut a = Frags::new();
    let mut b = Frags::new();
    for (off, n) in [(10u64, 5usize), (30, 2), (15, 5), (20, 10), (4, 300)] {
        let data = vec![off as u8; n];
        let want = a.after_insert(0, off, &data);
        a.insert(0, off, &data);
        let got = b.after_insert_c_b(0, off, &data, Tracked::assume_new());
        b.insert_c_b(0, off, &data, Tracked::assume_new());
        assert_eq!(got, want);
        assert_eq!((a.held(), a.count()), (b.held(), b.count()));
    }
    assert_eq!(a.run_end(4), b.run_end_w_b(4, Tracked::assume_new()));
    let (mut oa, mut ob) = (CapVec::new(64), CapVec::new(64));
    assert_eq!(a.take_front(4, 64, &mut oa), b.take_front_c_b(4, 64, &mut ob, Tracked::assume_new()));
    assert_eq!(oa.into_vec(), ob.into_vec());
}

#[test]
fn crypto_twins_read_what_arrived() {
    let mut c = CryptoStream::new();
    assert!(c.on_crypto_c_b(5, &[2; 5], Tracked::assume_new()).is_ok());
    assert!(c.on_crypto_c_b(0, &[1; 5], Tracked::assume_new()).is_ok());
    let mut out = CapVec::new(10);
    c.read_b(10, &mut out, Tracked::assume_new());
    assert_eq!(out.into_vec(), [vec![1u8; 5], vec![2u8; 5]].concat());
    c.retire_b(Tracked::assume_new());
    c.free_some_b(Tracked::assume_new());
}
