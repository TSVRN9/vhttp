//! The allocator's heap (`heap::model`) in machine memory: 64 records of 8 words at `hp`, and for each class a stack of
//! freed addresses and an area of blocks. `view` reads the heap from the records and the stacks alone, so a store
//! into a block changes nothing it says.
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::*;
use heap::model::*;
use vstd::prelude::*;

verus! {

/// The 8 bytes at `a`, little-endian.
pub open spec fn word(s: MState, a: int) -> u64 { le_bytes(s.mem, a as u64, 8) as u64 }

/// Word `j` of class `b`'s record (`heap::setup`): 0 the address past the top of its stack, 1 the stack's bottom, 2 the
/// first block never handed out, 3 the area's end, 4 the block size, 5 the area's start.
pub open spec fn rec_w(s: MState, hp: u64, b: int, j: int) -> u64 { word(s, hp + 64 * b + 8 * j) }

pub open spec fn class_v(s: MState, hp: u64, b: int) -> ClassV {
    let stk = rec_w(s, hp, b, 1);
    ClassV {
        lo: rec_w(s, hp, b, 5), end: rec_w(s, hp, b, 3), bump: rec_w(s, hp, b, 2),
        free: Seq::new(((rec_w(s, hp, b, 0) - stk) / 8) as nat, |i: int| word(s, stk + 8 * i)),
    }
}

/// The heap whose records are at `hp`.
pub open spec fn view(s: MState, hp: u64) -> HeapV { Seq::new(64, |b: int| class_v(s, hp, b)) }

/// The size of class `b`'s stack: room for the address of every block of its area.
pub open spec fn stk_len(s: MState, hp: u64, b: int) -> int {
    8 * ((rec_w(s, hp, b, 3) - rec_w(s, hp, b, 5)) / blk(b) as int)
}

pub open spec fn in_stk(s: MState, hp: u64, b: int, a: int) -> bool {
    rec_w(s, hp, b, 1) <= a < rec_w(s, hp, b, 1) + stk_len(s, hp, b)
}

/// The allocator's own bytes: the records and the stacks. Nothing else is written by its entry points, and nothing but
/// them may write these.
pub open spec fn own(s: MState, hp: u64, a: int) -> bool {
    hp <= a < hp + 4096 || exists|b: int| 0 <= b < 64 && #[trigger] in_stk(s, hp, b, a)
}

/// `[a, a + n)` is mapped and writable and does not wrap.
pub open spec fn rw_range(s: MState, a: int, n: int) -> bool {
    a + n <= u64::MAX && forall|x: u64| a <= x < a + n ==> #[trigger] s.mem.dom().contains(x) && s.wr.contains(x)
}

pub open spec fn off(a: int, n: int, c: int, m: int) -> bool { n <= 0 || m <= 0 || a + n <= c || c + m <= a }

/// Class `b`'s record: the stack holds whole words and has room, stack and area are there, off the records.
pub open spec fn cls_rep(s: MState, hp: u64, b: int) -> bool {
    let (top, stk, end, lo) = (rec_w(s, hp, b, 0), rec_w(s, hp, b, 1), rec_w(s, hp, b, 3), rec_w(s, hp, b, 5));
    let n = stk_len(s, hp, b);
    &&& stk <= top <= stk + n && (top - stk) % 8 == 0
    &&& lo < end ==> rec_w(s, hp, b, 4) == blk(b)
    &&& rw_range(s, stk as int, n) && rw_range(s, lo as int, end - lo)
    &&& off(hp as int, 4096, stk as int, n) && off(hp as int, 4096, lo as int, end - lo)
}

/// Class `b`'s stack meets neither class `d`'s area nor, for `b != d`, its stack.
pub open spec fn cls_apart(s: MState, hp: u64, b: int, d: int) -> bool {
    let (p, n) = (rec_w(s, hp, b, 1) as int, stk_len(s, hp, b));
    &&& off(p, n, rec_w(s, hp, d, 5) as int, rec_w(s, hp, d, 3) - rec_w(s, hp, d, 5))
    &&& b != d ==> off(p, n, rec_w(s, hp, d, 1) as int, stk_len(s, hp, d))
}

/// **The allocator's invariant**: `heap_inv` of the heap at `hp`, every part mapped, writable and apart from the others.
pub open spec fn heap_ok(s: MState, hp: u64) -> bool {
    &&& rw_range(s, hp as int, 4096)
    &&& heap_inv(view(s, hp))
    &&& forall|b: int| 0 <= b < 64 ==> #[trigger] cls_rep(s, hp, b)
    &&& forall|b: int, d: int| 0 <= b < 64 && 0 <= d < 64 ==> #[trigger] cls_apart(s, hp, b, d)
}

/// `s2` has the allocator's bytes of `s`, and what `s` maps and may write.
pub open spec fn own_same(s: MState, s2: MState, hp: u64) -> bool {
    &&& s2.mem.dom() == s.mem.dom() && s2.wr == s.wr
    &&& forall|a: u64| #[trigger] own(s, hp, a as int) ==> s2.mem[a] == s.mem[a]
}

} // verus!
