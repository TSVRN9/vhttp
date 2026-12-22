//! `contract_sem` for a function from one integer to an integer, from the start of the program's memory: nothing is left of the
//! two memories in the statement. `same_call` is proved here, from the environment and the dump alone.
use crate::contract::*;
use crate::contract::typed;
use crate::contract_sem::*;
use crate::mir::*;
use crate::sem::{inst_body, is_mut_ref, mir_entry, mir_run, mut_free, strip_pat, CallPolicy, Out};
use crate::sem_eff::*;
use crate::sem_heap::apart;
use crate::sem_eff_agree::*;
use crate::sem_eff_agree_b::{cap, lemma_enc};
use crate::sem_eff_ev::*;
use crate::sem_eff_okp::*;
use crate::sem_eff_okr::lemma_glob_mem;
use crate::sem_eff_oks::cls;
use crate::sem_eff_run::*;
use crate::sem_eff_ty::*;
use ctcore::sem::{Frame, Val};
use ctcore::syntax::IntTy as CTy;
use vstd::prelude::*;

verus! {

/// An integer type of Verus and the number a value of it is.
pub trait Num: Repr {
    spec fn cty() -> CTy;

    spec fn num(self) -> u128;

    proof fn num_holds(self, m: MirCrate, s: At, v: EV)
        ensures self.holds(m, s, v) == int_at(m, v, Self::cty(), self.num() as nat), self.num() < cap(pbytes(Self::cty()));

    proof fn num_now(self, o: Self)
        ensures self.now(o) ==> self == o;

    proof fn num_foot(self, m: MirCrate, s: At, v: EV)
        ensures self.foot(m, s, v) == no_foot();
}

macro_rules! num {
    ($($t:ty, $c:expr;)*) => { $( verus! {
impl Num for $t {
    open spec fn cty() -> CTy { $c }

    open spec fn num(self) -> u128 { self as u128 }

    proof fn num_holds(self, m: MirCrate, s: At, v: EV) { reveal_with_fuel(cap, 17); }

    proof fn num_now(self, o: Self) {}

    proof fn num_foot(self, m: MirCrate, s: At, v: EV) {}
}
    } )* };
}

num! { u8, CTy::U8; u16, CTy::U16; u32, CTy::U32; u64, CTy::U64; usize, CTy::Usize; }

impl Num for bool {
    open spec fn cty() -> CTy { CTy::Bool }

    open spec fn num(self) -> u128 { if self { 1 } else { 0 } }

    proof fn num_holds(self, m: MirCrate, s: At, v: EV) { reveal_with_fuel(cap, 17); }

    proof fn num_now(self, o: Self) {}

    proof fn num_foot(self, m: MirCrate, s: At, v: EV) {}
}

/// `insts[i]` takes one integer and returns one, of the types `A` and `R`.
pub open spec fn int1<A: Num, R: Num>(m: MirCrate, i: nat) -> bool {
    int_fn(m, i, A::cty(), R::cty())
}

/// The same, the types given.
pub open spec fn int_fn(m: MirCrate, i: nat, a: CTy, r: CTy) -> bool {
    inst_body(m, i) matches Some(b) && b.arg_count == 1 && b.locals@.len() > 1 && prim(m, b.locals@[1].ty) == Some(a) && prim(m, b.locals@[0].ty) == Some(r)
}

/// The argument, as `sem_eff` has it.
pub open spec fn int_arg<A: Num>(m: MirCrate, i: nat, a: A) -> Seq<EV> { seq![EV { ty: inst_body(m, i)->Some_0.locals@[1].ty, bs: enc(a.num() as nat, pbytes(A::cty()), None) }] }

/// The memory the program starts with.
pub open spec fn at0(m: MirCrate, e: EEnv) -> At { At { mem: glob_mem(m, e), io: seq![] } }

proof fn lemma_mem0(m: MirCrate, e: EEnv)
    requires glob_ok(m, e), e.num is None,
    ensures mem_ok(m, e, glob_mem(m, e)), spread(glob_mem(m, e)),
{
    let g = glob_mem(m, e);
    assert forall|k: int| 0 <= k < g.objs.len() implies (#[trigger] g.objs[k]).bytes.len() == g.objs[k].size && g.objs[k].addr + g.objs[k].size <= crate::sem_heap::HUSZ by {
        if g.objs[k].live { assert(room(Mem { objs: g.objs.update(k, Obj { live: false, ..g.objs[k] }), log: seq![], maps: seq![] }, g.objs[k].addr, g.objs[k].size, g.objs[k].align)); }
    }
    assert forall|j: int, k: int| 0 <= j < k < g.objs.len() && (#[trigger] g.objs[j]).live && (#[trigger] g.objs[k]).live && g.objs[j].size > 0 && g.objs[k].size > 0
        implies apart(g.objs[j].addr, g.objs[j].size, g.objs[k].addr, g.objs[k].size) by {
        let r = Mem { objs: g.objs.update(k, Obj { live: false, ..g.objs[k] }), log: seq![], maps: seq![] };
        assert(room(r, g.objs[k].addr, g.objs[k].size, g.objs[k].align));
        assert(r.objs[j] == g.objs[j]);
    }
}

pub proof fn lemma_arg<A: Num>(m: MirCrate, k: Both, i: nat, e: EEnv, a: A, slot: Val)
    requires inst_body(m, i) matches Some(b) && b.arg_count == 1 && b.locals@.len() > 1 && prim(m, b.locals@[1].ty) == Some(A::cty()),
    ensures
        cls(m, k.w, int_arg(m, i, a)), no_gd(int_arg(m, i, a)[0].bs), a.foot(m, at0(m, e), int_arg(m, i, a)[0]) == no_foot(), typed(m, i, int_arg(m, i, a)), a.holds(m, at0(m, e), int_arg(m, i, a)[0]),
        args_rep(m, glob_mem(m, e), inst_body(m, i)->Some_0, int_arg(m, i, a), seq![Val::Int(a.num())], seq![slot], seq![None]),
{
    let v = int_arg(m, i, a)[0];
    a.num_holds(m, at0(m, e), v);
    a.num_foot(m, at0(m, e), v);
    lemma_enc(a.num() as nat, pbytes(A::cty()), None);
    assert(cl(m, k.w, v.bs));
    assert(!is_mut_ref(m, v.ty));
    assert(strip_pat(m, v.ty) == v.ty);
}

/// **A function from an integer to an integer**: the number `sem` computes is a result that `f`'s `ensures` allows.
pub proof fn thm_int1<A: Num, R: Num, F: FnOnce(A) -> R>(m: MirCrate, pol: CallPolicy, k: Both, i: nat, f: F, e: EEnv, a: A, slot: Val, fuel: nat, x: u128)
    requires
        meets(m, i, f, true), both(m, pol, k, i), int1::<A, R>(m, i), call_requires(f, (a,)),
        e.strict && e.num is None && gives(e) && glob_ok(m, e) && globs_read(m, e) && ample(m, e, i, int_arg(m, i, a), at0(m, e)),
        mir_run(m, pol, i, mir_entry(m, i, seq![Val::Int(a.num())], seq![slot]), fuel) matches Out::Done(fr, _, _) && fr.slots.len() == 1 && fr.locals.len() > 0 && fr.locals[0] == Val::Int(x),
    ensures exists|r: R| #[trigger] call_ensures(f, (a,), r) && r.num() == x,
{
    let (vs, st, rs) = (int_arg(m, i, a), at0(m, e), seq![None::<Rg>]);
    lemma_mem0(m, e);
    lemma_glob_mem(m, k.w, e);
    lemma_arg(m, k, i, e, a, slot);
    let fr = mir_run(m, pol, i, mir_entry(m, i, seq![Val::Int(a.num())], seq![slot]), fuel)->Done_0;
    assert(mut_free(fr.locals[0]));
    let n = thm_honours(m, pol, k, i, f, e, (a,), vs, st, seq![Val::Int(a.num())], seq![slot], rs, fuel);
    lemma_num_back(m, i, f, a, vs, st, fr, rs, eff_run(m, e, i, vs, st.mem, st.io, n), x);
}

proof fn lemma_num_back<A: Num, R: Num, F: FnOnce(A) -> R>(m: MirCrate, i: nat, f: F, a: A, vs: Seq<EV>, st: At, fr: Frame, rs: Seq<Option<Rg>>, o: EOut, x: u128)
    requires o is Ret, as_promised(m, i, f, (a,), vs, st, fr, rs, o), fr.locals.len() > 0 && fr.locals[0] == Val::Int(x),
    ensures exists|r: R| #[trigger] call_ensures(f, (a,), r) && r.num() == x,
{
    let (bs, s) = (o->Ret_0, At { mem: o->Ret_1, io: o->Ret_2 });
    let (a2, r) = choose|a2: (A,), r: R| (a,).all_now(a2) && a2.all_left(m, s, vs) && #[trigger] call_ensures(f, a2, r) && r.holds(m, s, EV { ty: ret_ty(m, i), bs });
    a.num_now(a2.0);
    r.num_holds(m, s, EV { ty: ret_ty(m, i), bs });
    lemma_enc(r.num() as nat, pbytes(R::cty()), None);
    assert(a2 == (a,));
}

} // verus!
