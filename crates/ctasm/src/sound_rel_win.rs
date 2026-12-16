//! CT-ASM NUM-A (ruling COORD-CT34 (a)): `rel_win`'s window facts hold of a state the successor's `AbsSt` describes,
//! so `rel_win::rel_succ`'s facts hold wherever `rel::rel_post`'s do (`lemma_rel_win`, called from
//! `sound_rel::lemma_rel_steps`). With `sound_rel` and its siblings, a place `rel::rel_ok` is revealed (R-A3).
#[cfg(verus_keep_ghost)]
use crate::isa::gpr_index;
#[cfg(verus_keep_ghost)]
use crate::judge_mem::Env;
#[cfg(verus_keep_ghost)]
use crate::rel::*;
#[cfg(verus_keep_ghost)]
use crate::rel_win::*;
#[cfg(verus_keep_ghost)]
use crate::seed_wit::gpr_of;
#[cfg(verus_keep_ghost)]
use crate::sem::MState;
#[cfg(verus_keep_ghost)]
use crate::sound::*;
#[cfg(verus_keep_ghost)]
use crate::taint::*;
use vstd::prelude::*;

verus! {

proof fn lemma_gpr_ix(k: nat)
    requires k < 16,
    ensures gpr_index(gpr_of(k)) == k,
{
}

/// The window facts of the registers `0..k` hold of `t`.
proof fn lemma_win_facts(e: Env, f: Frame, b: AbsSt, t: MState, k: nat)
    requires desc(e, f, b, t), b.gpr.len() == 16, k <= 16,
    ensures forall|j: int| 0 <= j < win_facts(b.gpr, k).len() ==> holds(nu(e, f, b, t), #[trigger] win_facts(b.gpr, k)[j]),
    decreases k,
{
    if k > 0 {
        let k1 = (k - 1) as nat;
        lemma_win_facts(e, f, b, t, k1);
        let r = gpr_of(k1);
        lemma_gpr_ix(k1);
        let v = b.gpr[k1 as int];
        let w = win1(r, v);
        if wuse(v) {
            assert(val_ok(f, b.gpr[k1 as int], t.gpr[k1 as int]));
            crate::sound_rel_alu::lemma_rep_in(f, v, t.gpr[k1 as int]);
            assert(nu(e, f, b, t)(Var::G(r)) == rep(f, v, t.gpr[k1 as int]));
            assert(holds(nu(e, f, b, t), w[0]));
            assert(holds(nu(e, f, b, t), w[1]));
        }
        let p = win_facts(b.gpr, k1);
        assert(win_facts(b.gpr, k) == p + w);
        assert forall|j: int| 0 <= j < (p + w).len() implies holds(nu(e, f, b, t), #[trigger] (p + w)[j]) by {
            if j >= p.len() { assert((p + w)[j] == w[j - p.len()]); } else { assert((p + w)[j] == p[j]); }
        }
    }
}

/// A state's facts and its window facts hold of a state it describes (`rel_win::facts_w`).
pub proof fn lemma_facts_w(e: Env, f: Frame, a: AbsSt, s: MState)
    requires desc(e, f, a, s), rel_ok(e, f, a, s),
    ensures forall|j: int| 0 <= j < facts_w(a).len() ==> holds(nu(e, f, a, s), #[trigger] facts_w(a)[j]),
{
    reveal(rel_ok);
    let fs = facts_w(a);
    if a.gpr.len() == 16 {
        lemma_win_facts(e, f, a, s, 16);
        assert forall|j: int| 0 <= j < fs.len() implies holds(nu(e, f, a, s), #[trigger] fs[j]) by {
            if j < a.rel.facts.len() { assert(fs[j] == a.rel.facts[j]); } else { assert(fs[j] == win_facts(a.gpr, 16)[j - a.rel.facts.len()]); }
        }
    }
}

/// `rel_post`'s facts holding, with the successor's windows describing `t`, give `rel_succ`'s.
pub proof fn lemma_rel_win(e: Env, f: Frame, b: AbsSt, r: NumRelS, t: MState)
    requires desc(e, f, b, t), b.gpr.len() == 16, rel_ok(e, f, with_rel(b, r), t),
    ensures rel_ok(e, f, with_rel(b, NumRelS { facts: r.facts + win_facts(b.gpr, 16), cong: r.cong }), t),
{
    reveal(rel_ok);
    lemma_win_facts(e, f, b, t, 16);
    let b1 = with_rel(b, r);
    let fs = r.facts + win_facts(b.gpr, 16);
    let b2 = with_rel(b, NumRelS { facts: fs, cong: r.cong });
    assert(nu(e, f, b1, t) =~= nu(e, f, b, t));
    assert(nu(e, f, b2, t) =~= nu(e, f, b, t));
    assert forall|j: int| 0 <= j < fs.len() implies holds(nu(e, f, b2, t), #[trigger] fs[j]) by {
        if j < r.facts.len() { assert(fs[j] == r.facts[j]); } else { assert(fs[j] == win_facts(b.gpr, 16)[j - r.facts.len()]); }
    }
    assert forall|j: int| 0 <= j < b2.rel.cong.len() implies cong_holds(nu(e, f, b2, t), #[trigger] b2.rel.cong[j]) by {
        assert(cong_holds(nu(e, f, b1, t), b1.rel.cong[j]));
    }
}

} // verus!
