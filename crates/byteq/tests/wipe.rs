//! `wipe` sanity checks (rule 10: tests carry no claim): what the selftest vectors of tools/ct-driver/selftest.txt say.
use byteq::wipe::*;

#[test]
fn wipes_zero_the_buffer() {
    macro_rules! zero {
        ($($f:ident $t:ty, $n:literal;)*) => { $(
            let mut a: [$t; $n] = [0xa5; $n];
            $f(&mut a);
            assert_eq!(a, [0; $n]);
        )* };
    }
    zero! {
        wipe12 u8, 12; wipe16 u8, 16; wipe32 u8, 32; wipe64 u8, 64; wipe96 u8, 96; wipe128 u8, 128; wipe129 u8, 129;
        wipe176 u8, 176; wipe256 u8, 256; wipe512 u8, 512; wipe579 u8, 579; wipe4096 u8, 4096; wipe_u32x8 u32, 8;
        wipe_u32x64 u32, 64; wipe_u64x4 u64, 4;
    }
    let mut v = vec![0xa5u8; 4];
    let _ = wipe_bytes(&mut v);
    assert_eq!(v, [0; 4]);
    let mut v = vec![1u16, 2, 0xffff];
    let _ = wipe_u16s(&mut v);
    assert_eq!(v, [0; 3]);
}
