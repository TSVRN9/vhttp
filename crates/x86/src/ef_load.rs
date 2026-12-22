//! **A typed read from a seen object** (docs/x86/bytes.md §1): the value is, byte for byte, what the machine has there, for a value of any type.
//!
//! MIR takes the bytes of a pointer that it reads as numbers from `EEnv::num`; the simulation chooses the machine's bytes for them (`shows`). So there is no case
//! in which an integer read is refused, and none for the type: `ctmir::sem_eff_kept::thm_get` says that a typed copy keeps, forgets or strips bytes and does nothing else.
#[cfg(verus_keep_ghost)]
use crate::abi_val::{mem_rd, rd_le};
use crate::ef_go::Nums;
#[cfg(verus_keep_ghost)]
use crate::ef_mem::{lemma_part, lemma_phase, thm_load};
#[cfg(verus_keep_ghost)]
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::eff_abi::*;
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
use crate::state::MState;
use ctmir::mir::MirCrate;
use ctmir::sem_eff::{EEnv, Mem, Pl, PV};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{dec_pv, load, AB};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::{get, has_prov};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_kept::{read1, thm_get};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ty::szal;
use vstd::prelude::*;

verus! {

/// The numbers `f` for a read of `n` bytes at `p` are the bytes that the machine has at `x`.
pub open spec fn shows(f: Nums, mem: Mem, p: PV, s: MState, x: u64, n: nat) -> bool { forall|i: int| 0 <= i < n ==> #[trigger] f(mem, p)[i] == s.mem[wrap(x + i)] }

/// Bytes read are represented if those in memory are.
proof fn lemma_read_rep(kn: Known, mem: Mem, l: Lie, bs: Seq<AB>, ph: nat, rd: spec_fn(int) -> u8, ns: Seq<u8>, y: Seq<AB>)
    requires
        bytes_rep(kn, mem, l, bs, ph, rd), y.len() == bs.len(), forall|i: int| 0 <= i < bs.len() ==> #[trigger] ns[i] == rd(i),
        forall|i: int| 0 <= i < bs.len() ==> read1(bs[i], ns[i], #[trigger] y[i]),
    ensures bytes_rep(kn, mem, l, y, ph, rd),
{
    hide(ptr_rep);
    assert forall|i: int| 0 <= i < y.len() implies #[trigger] byte_rep(kn, mem, l, y, ph, i, rd) by {
        assert(byte_rep(kn, mem, l, bs, ph, i, rd));
        assert(read1(bs[i], ns[i], y[i]));
        if has_prov(y[i]) && word_at(y, ph, i) is Some {
            let j = word_of(ph, i);
            let (w, z) = (y.subrange(j, j + 8), bs.subrange(j, j + 8));
            assert forall|k: int| 0 <= k < 8 implies w[k] == z[k] by {
                assert(has_prov(w[k]));
                assert(read1(bs[j + k], ns[j + k], y[j + k]));
            }
            assert(w =~= z);
        }
    }
}

/// **A typed read at `p`, for which the machine has the word `x`.**
pub proof fn thm_read(kn: Known, l: Lie, s: MState, m: MirCrate, e: EEnv, mem: Mem, pl: Pl, x: u64)
    requires
        mem_rep(kn, mem, l, s), ptr_rep(kn, mem, l, pl.p, x as nat), get(m, e, mem, pl) is Ok, e.num is Some,
        szal(m, pl.ty) matches Some((n, _)) ==> n > 0 && shows(e.num->Some_0, mem, pl.p, s, x, n),
    ensures bytes_rep(kn, mem, l, get(m, e, mem, pl)->Ok_0.bs, pl.p.addr, mem_rd(s.mem, x as int)),
{
    hide(mem_rep);
    hide(ptr_rep);
    hide(bytes_rep);
    let (n, al) = szal(m, pl.ty)->Some_0;
    thm_get(m, e, mem, pl);
    thm_load(kn, mem, l, s, e.strict, pl.p, n, al, x as nat);
    lemma_read_rep(kn, mem, l, load(e.strict, mem, pl.p, n, al)->Ok_0, pl.p.addr, mem_rd(s.mem, x as int), (e.num->Some_0)(mem, pl.p), get(m, e, mem, pl)->Ok_0.bs);
}

} // verus!
