//! **What an access in MIR lets the machine do** (docs/x86/calls.md §2.4a): a typed read or write of a seen object is defined only if the object lives and has the bytes, and of a seen
//! object the run may read every byte, and write it if MIR may (`ef_seg::reach`). So after the access `Node::Can` of the place is a fact of the path, and the machine's own
//! access finds it there (`tv_step_rg::can_at`).
use crate::ef_seg::*;
#[cfg(verus_keep_ghost)]
use crate::ef_sim::Pt;
use crate::ef_state::*;
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::eff_abi::*;
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
#[cfg(verus_keep_ghost)]
use crate::tv_cut::lemma_facts_ext;
#[cfg(verus_keep_ghost)]
use crate::tv_mt::lemma_ext_refl;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{target, Mem, Pl, Prov, PV};
use vstd::prelude::*;

verus! {

/// The `n` bytes at `p` are a living object's, which `w` asks may be written.
pub open spec fn has(mem: Mem, p: PV, n: nat, w: bool) -> bool { n == 0 || (target(mem, p, n) matches Some((id, _)) && (w ==> mem.objs[id as int].wr)) }

/// After an access of `n` bytes at the place `d`, a write if `w`, not only the facts `f1` hold but `f2`.
#[verifier::opaque]
pub open spec fn granted(ns: Seq<Node>, st: SSt, d: SPl, n: nat, w: bool, f1: Seq<Fact>, f2: Seq<Fact>) -> bool {
    forall|b: Bk, v: Vw, p: Pt, pl: Pl| #[trigger] mir_ok(ns, st, b, v, p) && facts_ok(ns, b.q, f1) && #[trigger] pl_ok(v, ns, b.q, d, pl) && has(v.mem, pl.p, n, w) ==> facts_ok(ns, b.q, f2)
}

/// The run may do with the bytes at the machine's word for `p` what MIR may with those at `p`.
proof fn lemma_may(b: Bk, v: Vw, s: crate::state::MState, p: PV, x: u64, n: u64, w: bool)
    requires reach(b, v), mem_rep(v.kn, v.mem, v.l, s), ptr_rep(v.kn, v.mem, v.l, p, x as nat), n > 0, has(v.mem, p, n as nat, w),
    ensures may_at(b.q.may, x, n, w), lv_at(b.q.lv, x, n),
{
    let (id, d) = target(v.mem, p, n as nat)->Some_0;
    let o = v.mem.objs[id as int];
    if frozen(v.mem, id) {
        let a = choose|a: nat| #[trigger] v.kn.copy.contains((id, a)) && x == wrap(a + p.addr - o.addr);
        assert(obj_rep(v.kn, v.mem, v.l, o, a, s));
        assert(x == a + d);
        assert forall|y: u64| x <= y < x + n implies #[trigger] b.q.may.contains((y, w)) by { assert(on_copy(v.kn, v.mem, id, a, y)); }
        assert forall|y: u64| x <= y < x + n implies #[trigger] b.q.lv.contains(y) by { assert(on_copy(v.kn, v.mem, id, a, y)); }
    } else {
        let a = (v.l.at)(id)->Some_0;
        assert(seen(v.mem, v.l, id));
        assert(obj_rep(v.kn, v.mem, v.l, o, a, s));
        assert(x == a + d);
        assert forall|y: u64| x <= y < x + n implies #[trigger] b.q.may.contains((y, w)) by { assert(on_obj(v.mem, v.l, id, y)); }
        assert forall|y: u64| x <= y < x + n implies #[trigger] b.q.lv.contains(y) by { assert(on_obj(v.mem, v.l, id, y)); }
    }
}

/// An access that MIR makes is one of a living object's bytes.
pub proof fn lemma_has_get(m: ctmir::mir::MirCrate, e: ctmir::sem_eff::EEnv, mem: Mem, pl: Pl)
    requires ctmir::sem_eff_ev::get(m, e, mem, pl) is Ok,
    ensures ctmir::sem_eff_ty::szal(m, pl.ty) matches Some((n, _)) && has(mem, pl.p, n as nat, false),
{
}

pub proof fn lemma_has_set(m: ctmir::mir::MirCrate, e: ctmir::sem_eff::EEnv, mem: Mem, pl: Pl, bs: Seq<ctmir::sem_eff::AB>)
    requires ctmir::sem_eff_ev::set(m, e, mem, pl, bs) is Ok,
    ensures ctmir::sem_eff_ty::szal(m, pl.ty) matches Some((n, _)) && has(mem, pl.p, n as nat, true),
{
}

/// The facts after an access of `n` bytes at `d`.
#[verifier::loop_isolation(false)]
pub fn permit(a: &mut Arena, fs: Vec<Fact>, Ghost(st): Ghost<SSt>, d: &SPl, n: usize, w: bool) -> (r: Vec<Fact>)
    requires old(a).wf(), facts_in(old(a).ns@, fs@), pl_in(old(a).ns@, *d), st_in(old(a).ns@, st),
    ensures final(a).wf(), ext(*old(a), *final(a)), facts_in(final(a).ns@, r@), granted(final(a).ns@, st, *d, n as nat, w, fs@, r@),
{
    let ghost a0 = *a;
    proof { lemma_ext_refl(*a); }
    let x = match d.p { PK::Word(x) if n > 0 => x, _ => { proof { reveal(granted); } return fs } };
    let k = konst(a, n as u64);
    let ghost a1 = *a;
    let t = intern(a, Node::Can(w, x, k));
    let ghost a2 = *a;
    let l = intern(a, Node::Live(x, k));
    proof { lemma_ext_trans(a1, a2, *a); lemma_ext_trans(a0, a1, *a); lemma_facts_ext(a0, *a, fs@); }
    let mut m = crate::tv_was::woken(a, &fs, x, n as u64);
    let ghost m0 = m@;
    m.push(Fact { t, v: 1 });
    m.push(Fact { t: l, v: 1 });
    proof { assert forall|j: int| 0 <= j < m@.len() implies (#[trigger] m@[j]).t < a.ns@.len() by { if j < m0.len() { assert(m@[j] == m0[j]); } } }
    let ghost f0 = fs@;
    let r = crate::tv_was::with_facts(a, fs, &m);
    proof {
        let ns = a.ns@;
        assert(granted(ns, st, *d, n as nat, w, f0, r@)) by {
            reveal(granted);
            assert forall|b: Bk, v: Vw, p: Pt, pl: Pl| #[trigger] mir_ok(ns, st, b, v, p) && facts_ok(ns, b.q, f0) && #[trigger] pl_ok(v, ns, b.q, *d, pl) && has(v.mem, pl.p, n as nat, w) implies facts_ok(ns, b.q, r@) by {
                crate::ef_store::lemma_st_facts(cx_of(b, v), ns, b.q, st, p.c);
                lemma_may(b, v, virt(cx_of(b, v), ns, b.q, st.log@), pl.p, val(ns, b.q, x), n as u64, w);
                lemma_ext_val(a1, *a, b.q, k);
                lemma_ext_val(a2, *a, b.q, t);
                assert(val(ns, b.q, t) == 1);
                assert(val(ns, b.q, l) == 1);
                assert(facts_ok(ns, b.q, m0));
                assert(facts_ok(ns, b.q, m@)) by { assert forall|j: int| 0 <= j < m@.len() implies val(ns, b.q, (#[trigger] m@[j]).t) == m@[j].v by { if j < m0.len() { assert(m@[j] == m0[j]); } } }
            }
        }
    }
    r
}

} // verus!
