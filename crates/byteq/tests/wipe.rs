//! `wipe` sanity checks (rule 10: tests carry no claim).
use byteq::wipe::*;

#[test]
fn wipes_zero_the_buffer() {
    let mut a = [7u8; 32];
    wipe32(&mut a);
    assert_eq!(a, [0u8; 32]);
    let mut v = vec![7u8; 40];
    let _ = wipe_prefix(&mut v, 32);
    assert_eq!((&v[..32], &v[32..]), (&[0u8; 32][..], &[7u8; 8][..]));
}
