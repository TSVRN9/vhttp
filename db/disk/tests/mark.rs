//! The block code on random tears and damage: what `decode` is proved to say, run.
use db_disk::mark::{decode, encode_block, Read, TEXT};

struct Rng(u64);
impl Rng {
    fn next(&mut self, n: u64) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 % n) as usize
    }
    fn text(&mut self) -> Vec<u8> {
        (0..TEXT).map(|_| self.next(256) as u8).collect()
    }
}

#[test]
fn a_block_is_whole_torn_or_damaged() {
    let (mut whole, mut torn, mut damaged) = (0, 0, 0);
    for seed in 1..=4000 {
        let mut r = Rng(seed * 0x9e37_79b9);
        let t = r.next(2) == 0;
        let (c, o) = (r.text(), r.text());
        let (y, old) = (encode_block(&c, t), encode_block(&o, !t));
        // some bytes did not land: any, few that lie close, or none
        let mut x = y.clone();
        match r.next(4) {
            0 => (0..x.len()).for_each(|i| if r.next(2) == 0 { x[i] = old[i] }),
            1 => {
                let k = r.next(4093);
                (k..k + 4).for_each(|i| if r.next(2) == 0 { x[i] = old[i] });
            }
            2 => (0..r.next(3)).for_each(|_| { let i = r.next(4096); x[i] = old[i] }),
            _ => (),
        }
        let mut got = x.clone();
        if r.next(2) == 0 {
            let k = r.next(4093);
            // the phase only, or anything
            let flip = r.next(2) == 0;
            (k..k + 4).for_each(|i| got[i] = if flip { got[i] ^ 0x80 } else { r.next(256) as u8 });
        }
        match decode(&got, t) {
            Read::Whole(v) => { assert!(v == c); whole += 1; }
            Read::Torn => { assert!(x != y); torn += 1; }
            Read::Damaged => { assert!(got != x); damaged += 1; }
        }
        assert!(matches!(decode(&old, t), Read::Torn));
    }
    assert!(whole > 500 && torn > 500 && damaged > 100, "{whole} {torn} {damaged}");
}
