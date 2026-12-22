//! The load base of an executable at fixed addresses is 0, seen from the regions alone, and what follows for the forms that fault on an
//! address that is no multiple of 16. `tv_rom::roms` gives one word of such an image twice, as `v` and as `base + v` (`tv_rom::rom_at` allows
//! both only when the image is fixed); both hold in one entry state only for base 0. Then a RIP-relative address is a constant.
//! Accepted: MOVAPS and MOVDQA from the image when the regions have such a pair and the address is a multiple of 16. Refused: any other.
use crate::abi::Layout;
use crate::isa::*;
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::*;
#[cfg(verus_keep_ghost)]
use crate::tv_step_base::*;
use crate::tv_step_opnd::*;
use crate::tv_sym::*;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// The load base is 0 in every entry state the regions hold in.
pub open spec fn base0(gs: Seq<Rg>) -> bool { forall|lay: Layout, s0: MState| #[trigger] rgs_ok(gs, lay, s0) ==> lay.base == 0 }

proof fn lemma_twins(gs: Seq<Rg>, j: int, k: int, at: u64, v: u64)
    requires
        0 <= j < gs.len(), 0 <= k < gs.len(), gs[j].len == (RLen::Rom { at, v, rel: false }), gs[k].len == (RLen::Rom { at, v, rel: true }), gs[j].w == 8, gs[k].w == 8,
    ensures base0(gs),
{
    assert forall|lay: Layout, s0: MState| #[trigger] rgs_ok(gs, lay, s0) implies lay.base == 0 by {
        assert(crate::tv_mem::rg_ok(gs[j], lay, s0) && crate::tv_mem::rg_ok(gs[k], lay, s0));
        assert(bmod(8) == 0x1_0000_0000_0000_0000);
        assert(wrap(lay.base + v) as nat == v as nat % bmod(8));
    }
}

/// Whether some word is there both as `v` and as `base + v`.
pub fn base0_x(gs: &Vec<Rg>) -> (r: bool)
    ensures r ==> base0(gs@),
{
    let mut k = gs.len();
    while k > 0
        invariant k <= gs@.len(),
        decreases k,
    {
        k -= 1;
        if let RLen::Rom { at, v, rel: true } = gs[k].len {
            if gs[k].w == 8 {
                let mut j: usize = 0;
                while j < gs.len()
                    invariant k < gs@.len(), gs@[k as int].len == (RLen::Rom { at, v, rel: true }), gs@[k as int].w == 8,
                    decreases gs@.len() - j,
                {
                    if let RLen::Rom { at: b, v: u, rel: false } = gs[j].len {
                        if b == at && u == v && gs[j].w == 8 { proof { lemma_twins(gs@, j as int, k as int, at, v); } return true; }
                    }
                    j += 1;
                }
            }
        }
    }
    false
}

/// The RIP-relative address of an instruction that ends at image offset `to` is a multiple of 16.
pub fn rip16(gs: &Vec<Rg>, mm: Mem, to: u64) -> (r: bool)
    ensures r ==> mm.rip && forall|ns: Seq<Node>, q: Rho, lay: Layout, s0: MState, m: MS, stk: u64, s: MState| #[trigger] rel(ns, q, lay, s0, m, stk, s) && q.gs == gs@
        && s.rip == wrap(lay.base + to) ==> ea(s, mm, s.rip) % 16 == 0,
{
    if !mm.rip || to.wrapping_add(i2u(mm.disp)) % 16 != 0 || !base0_x(gs) { return false; }
    proof {
        assert forall|ns: Seq<Node>, q: Rho, lay: Layout, s0: MState, m: MS, stk: u64, s: MState| #[trigger] rel(ns, q, lay, s0, m, stk, s) && q.gs == gs@
            && s.rip == wrap(lay.base + to) implies ea(s, mm, s.rip) % 16 == 0 by {
            lemma_rel_facts(ns, q, lay, s0, m, stk, s);
            assert(rgs_ok(gs@, lay, s0));
            assert(s.rip == to);
            lemma_add_wrap_r(to as int, mm.disp as int);
        }
    }
    true
}

} // verus!
