//! **A copy of a length that is no constant** (docs/x86/calls.md §3): MIR's `copy_nonoverlapping` (and `ptr::copy`) against the machine's `memcpy` or `memmove`. Both sides stand at the copy and
//! both have made it, byte by byte, so the length may be any term.
//!
//! The bytes that MIR copies keep their provenance, and memory is related by the aligned word (`eff_abi::byte_rep`): a pointer counts where its eight bytes are one word. A copy of whole words
//! (`whole`) moves pointers as they are. Any other could cut one in two, or put parts of two together to a word that MIR takes for a pointer and whose bytes the machine has not, for addresses are not the
//! same on both sides. That the bytes of such a copy are of no pointer is what `torn` says not to be so; it is a statement on MIR alone, and is a hypothesis where the copy is used.
#[cfg(verus_keep_ghost)]
use crate::abi_val::mem_rd;
#[cfg(verus_keep_ghost)]
use crate::ef_leaf::whole_objs;
#[cfg(verus_keep_ghost)]
use crate::ef_mem::*;
#[cfg(verus_keep_ghost)]
use crate::eff_abi::*;
use crate::eff_abi::{Known, Lie};
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::{mapped, wrap, writable};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{load, store, target};
use ctmir::sem_eff::{Mem, AB, PV};
use vstd::prelude::*;

verus! {

// ---- memory ----

/// The copy moves whole words.
pub open spec fn whole(p: PV, q: PV, n: nat) -> bool { p.addr % 8 == 0 && q.addr % 8 == 0 && n % 8 == 0 }

/// The byte is of no pointer.
pub open spec fn plain_ab(b: AB) -> bool { b matches AB::By(_, p) ==> p is None }

/// The copy of `bs` from `p` to `q` may cut a pointer in two or make one of parts.
pub open spec fn torn(bs: Seq<AB>, p: PV, q: PV) -> bool { !whole(p, q, bs.len()) && exists|i: int| 0 <= i < bs.len() && !plain_ab(#[trigger] bs[i]) }

/// The machine copied `n` bytes from `xs` to `xd`, as they were before.
pub open spec fn copied(s: MState, t: MState, xs: nat, xd: nat, n: nat) -> bool {
    t.wr == s.wr && t.mem.dom() == s.mem.dom() && forall|y: u64| #[trigger] t.mem[y] == if xd <= y < xd + n { s.mem[wrap(xs + (y - xd))] } else { s.mem[y] }
}

/// One byte of the copy, `k` from its start, in the object that takes it.
proof fn lemma_byte(kn: Known, mem: Mem, l: Lie, s: MState, t: MState, p: PV, q: PV, bs: Seq<AB>, o: Seq<AB>, ph: nat, off: nat, a: int, xs: nat, xd: nat, k: int)
    requires
        0 <= k < bs.len(), copied(s, t, xs, xd, bs.len()), bytes_rep(kn, mem, l, bs, p.addr, mem_rd(s.mem, xs as int)), !torn(bs, p, q), xd == a + off, 0 <= a, xd + bs.len() <= u64::MAX,
        q.addr == ph + off, off + bs.len() <= o.len(), forall|j: int| 0 <= j < bs.len() ==> #[trigger] o[off + j] == bs[j],
    ensures byte_rep(kn, mem, l, o, ph, off + k, mem_rd(t.mem, a)),
{
    hide(ptr_rep);
    let (f, g, i) = (mem_rd(t.mem, a), mem_rd(s.mem, xs as int), off + k);
    assert forall|j: int| 0 <= j < bs.len() implies #[trigger] g(j) == f(off + j) by {
        assert(wrap(a + (off + j)) == xd + j);
        assert(t.mem[(xd + j) as u64] == s.mem[wrap(xs + j)]);
    }
    assert(o[off + k] == bs[k]);
    assert(byte_rep(kn, mem, l, bs, p.addr, k, g));
    assert(g(k) == f(off + k));
    if !plain_ab(bs[k]) {
        assert(whole(p, q, bs.len()));
        let j = word_of(p.addr, k);
        assert(j == k - k % 8 && 0 <= j && j + 8 <= bs.len()) by (nonlinear_arith) requires j == k - (p.addr + k) % 8, p.addr % 8 == 0, bs.len() % 8 == 0, 0 <= k < bs.len();
        assert(word_of(ph, i) == off + j) by (nonlinear_arith) requires word_of(ph, i) == i - (ph + i) % 8, i == off + k, (ph + off) % 8 == 0, j == k - k % 8;
        let (u, w) = (o.subrange(off + j, off + j + 8), bs.subrange(j, j + 8));
        assert forall|x: int| 0 <= x < 8 implies #[trigger] u[x] == w[x] by { assert(o[off + (j + x)] == bs[j + x]); }
        assert(u =~= w);
        lemma_rd_moved(f, g, off as int, j, 8);
    }
}

/// **Both sides copy.** MIR reads `n` bytes at `p` and writes them at `q`, the machine at its words `xs` and `xd` for them, and memory is related as before.
pub proof fn thm_copied(kn: Known, mem: Mem, l: Lie, s: MState, t: MState, p: PV, q: PV, n: nat, al: nat, al2: nat, xs: nat, xd: nat)
    requires
        mem_rep(kn, mem, l, s), whole_objs(mem), n > 0, ptr_rep(kn, mem, l, p, xs), ptr_rep(kn, mem, l, q, xd), load(false, mem, p, n, al) matches Ok(bs) && store(false, mem, q, bs, al2) is Ok && !torn(bs, p, q),
        copied(s, t, xs, xd, n),
    ensures ({
        let mem2 = store(false, mem, q, load(false, mem, p, n, al)->Ok_0, al2)->Ok_0;
        &&& mem_rep(kn, mem2, l, t) && whole_objs(mem2) && forall|top: int| #[trigger] low(mem, l, top) ==> low(mem2, l, top)
        &&& forall|z: PV, y: nat| #[trigger] ptr_rep(kn, mem2, l, z, y) == ptr_rep(kn, mem, l, z, y)
    }),
{
    hide(mem_rep);
    hide(ptr_rep);
    hide(obj_rep);
    hide(byte_rep);
    let bs = load(false, mem, p, n, al)->Ok_0;
    let mem2 = store(false, mem, q, bs, al2)->Ok_0;
    thm_load(kn, mem, l, s, false, p, n, al, xs);
    lemma_target(kn, mem, l, s, q, n, xd);
    let (id, off) = target(mem, q, n)->Some_0;
    let a = base(mem, q, xd);
    let o = mem2.objs[id as int].bytes;
    assert forall|i: int| off <= i < off + n implies #[trigger] byte_rep(kn, mem, l, o, mem.objs[id as int].addr, i, mem_rd(t.mem, a)) by {
        lemma_byte(kn, mem, l, s, t, p, q, bs, o, mem.objs[id as int].addr, off, a, xs, xd, i - off);
    }
    thm_store(kn, mem, l, s, t, false, q, bs, al2, xd);
}

} // verus!
