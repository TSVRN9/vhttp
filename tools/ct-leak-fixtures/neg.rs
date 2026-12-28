//! scripts/ct-llvm.sh's self-test: a crate named `crypto` with a `bignum::ct_mask`, built as IR. `branches` and `indexes`
//! leak the mask and must be found; `selects_by_and` must not.
pub mod bignum {
    #[inline(never)]
    pub fn ct_mask(b: u64) -> u64 {
        0u64.wrapping_sub(b)
    }

    #[inline(never)]
    pub fn branches(b: u64, out: &mut Vec<u64>) {
        if ct_mask(b) != 0 {
            out.push(1);
        }
    }

    #[inline(never)]
    pub fn indexes(b: u64, t: &[u8; 256]) -> u8 {
        t[(ct_mask(b) & 0xff) as usize]
    }

    #[inline(never)]
    pub fn selects_by_and(b: u64, x: u64, y: u64) -> u64 {
        let m = ct_mask(b);
        (x & m) | (y & !m)
    }
}
