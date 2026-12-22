//! `wipe` sanity checks (rule 10: tests carry no claim).
use byteq::wipe::*;
use vstd::prelude::Tracked;

#[test]
fn wipes_zero_the_buffer() {
    let mut a = [7u8; 32];
    wipe32(&mut a);
    assert_eq!(a, [0u8; 32]);
    let mut v = vec![7u8; 40];
    let _ = wipe_prefix(&mut v, 32, Tracked::assume_new());
    assert_eq!((&v[..32], &v[32..]), (&[0u8; 32][..], &[7u8; 8][..]));
}

#[test]
fn take_moves_the_bytes_out() {
    let mut v: Vec<u8> = (0..32).collect();
    assert_eq!(take32(&mut v, Tracked::assume_new()).0.to_vec(), (0..32).collect::<Vec<u8>>());
    assert_eq!(v, vec![0u8; 32]);
}
