//! The budgeted varint parser (FD-7) agrees with the ghost-cost one it sits beside. In plain Rust the budget is
//! erased, so a test passes `Tracked::assume_new()` (tests are sanity checks and carry no claim, rule 10).
use vstd::prelude::*;

#[test]
fn varint() {
    for b in [&[0x25u8][..], &[0x7b, 0xbd], &[0xc2, 0x19, 0x7c, 0x5e, 0xff, 0x14, 0xe8, 0x8c], &[0x40]] {
        assert_eq!(wire::varint::parse_varint_w_b(b, Tracked::assume_new()), wire::varint::parse_varint(b));
    }
}
