//! **All that the contract theorems ask of a dump and one of its functions, checked** (`x_ready`): it is in both subsets (`contract_sem::both`), and there is
//! an environment that loads the globals and has room for every call of it (`env0`, `thm_env`).
#[cfg(verus_keep_ghost)]
use crate::contract::*;
#[cfg(verus_keep_ghost)]
use crate::contract_int::*;
#[cfg(verus_keep_ghost)]
use crate::contract_sem::{ample, both, Both};
use crate::eval_tab::{ix_calls, t_drop_row, t_inst_body, t_inst_idx, t_rigid};
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::policy::cpol;
use crate::policy::Policy;
#[cfg(verus_keep_ghost)]
use crate::sem::{drop_row, find, inst_body, inst_idx, rigid, CallPolicy};
#[cfg(verus_keep_ghost)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_leaf::*;
use crate::sem_eff_lay::{x_const_mem, x_lay};
use crate::sem_eff_ok::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_okp::minv;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_okr::{lemma_alloc_bytes, lemma_glob_mem};
#[cfg(verus_keep_ghost)]
use crate::sem_eff_oks::{body_at, cls};
use crate::sem_eff_okx::*;
use crate::sem_eff_plain::x_plain_set;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_room::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_run::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
use crate::sem_eff_xm::XEnv;
pub use ctcore::syntax::IntTy;
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ the environment

/// Global `k` at slot `k + 1`, locals and heap blocks at a free slot among the first `n + 1`.
pub open spec fn env0(n: nat) -> EEnv {
    EEnv {
        io: |io: Io, c: IoCall| arbitrary(), map: |ms: Seq<(nat, nat)>, z: nat| 0, heap: crate::sem_eff_room::pick(n), stack: crate::sem_eff_room::pick(n), glob: |k: nat| slot() * (k + 1), func: |i: InstanceDef| 1,
        cmp: |a: Seq<u8>, b: Seq<u8>| 0, strict: true, num: None,
    }
}

/// Every global that is memory can be read (`full` names them all) and fits a slot.
pub open spec fn globs_fit(m: MirCrate, full: Wit) -> bool {
    m.allocs@.len() < 0x4000_0000 && forall|k: int| 0 <= k < m.allocs@.len() ==> ((#[trigger] m.allocs@[k]).alloc matches GlobalAlloc::Memory(a) ==> alloc_st(m, full, a) && small(a.bytes@.len(), a.align as nat))
}

pub proof fn lemma_env(m: MirCrate, full: Wit, n: nat)
    requires globs_fit(m, full),
    ensures gives(env0(n)), glob_ok(m, env0(n)), globs_read(m, env0(n)), slots(glob_mem(m, env0(n))),
{
    let e = env0(n);
    let g = glob_mem(m, e).objs;
    assert forall|k: int| 0 <= k < g.len() implies ((#[trigger] g[k]).live <==> m.allocs@[k].alloc is Memory) && (g[k].live ==> g[k].addr == slot() * (k + 1) && small(g[k].size, g[k].align)) by {
        if let GlobalAlloc::Memory(a) = m.allocs@[k].alloc { lemma_alloc_bytes(m, full, e, a); }
    }
    assert(slots(glob_mem(m, e))) by {
        reveal(slots);
        assert forall|q: int| 0 <= q < g.len() && (#[trigger] g[q]).live implies g[q].addr % slot() == 0 && g[q].size <= slot() by {
            assert((slot() * (q + 1)) % slot() as int == 0) by { vstd::arithmetic::div_mod::lemma_mod_multiples_basic(q + 1, slot() as int); }
        }
    }
    assert forall|k: int| 0 <= k < g.len() implies ((#[trigger] g[k]).live ==> room(Mem { objs: g.update(k, Obj { live: false, ..g[k] }), log: seq![], maps: seq![] }, g[k].addr, g[k].size, g[k].align)) by {
        if g[k].live { lemma_slot_al(k as nat, g[k].align); }
    }
}

proof fn lemma_slot_al(k: nat, al: nat)
    requires al > 0, slot() % al == 0,
    ensures (slot() * (k + 1)) % al == 0,
{
    let c = slot() / al;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(slot() as int, al as int);
    assert(slot() * (k + 1) == (c * (k + 1)) * al) by (nonlinear_arith) requires slot() == al * c;
    vstd::arithmetic::div_mod::lemma_mod_multiples_basic((c * (k + 1)) as int, al as int);
}

fn x_small(z: usize, al: u64) -> (r: bool)
    ensures r ==> small(z as nat, al as nat),
{
    z as u64 <= 0x1_0000_0000u64 && al > 0 && 0x1_0000_0000u64 % al == 0
}

/// The witness that names every global and every function.
fn all_on(m: &MirCrate, ids: usize) -> (r: Wit) {
    let mut ga: Vec<bool> = Vec::new();
    for k in 0..m.allocs.len() { ga.push(true); }
    let mut fp: Vec<bool> = Vec::new();
    for k in 0..ids { fp.push(true); }
    Wit { s: Vec::new(), rs: Vec::new(), ga, fp, nd: Vec::new() }
}

fn x_globs_fit(cx: &Cx) -> (r: bool)
    requires cx_ok(*cx),
    ensures r ==> globs_fit(*cx.m, *cx.w),
{
    if cx.m.allocs.len() >= 0x4000_0000 { return false; }
    for k in 0..cx.m.allocs.len()
        invariant cx_ok(*cx), forall|i: int| 0 <= i < k ==> ((#[trigger] cx.m.allocs@[i]).alloc matches GlobalAlloc::Memory(a) ==> alloc_st(*cx.m, *cx.w, a) && small(a.bytes@.len(), a.align as nat)),
    {
        if let GlobalAlloc::Memory(a) = &cx.m.allocs[k].alloc { if !x_alloc_st(cx, a) || !x_small(a.bytes.len(), a.align) { return false; } }
    }
    true
}

// ------------------------------------------------------------------ the rank

pub open spec fn rkf(rk: Seq<usize>) -> spec_fn(nat) -> nat { |j: nat| if j < rk.len() { rk[j as int] as nat } else { 0 } }

/// `insts[g]` is in the table and `down` from a function with `n` locals and rank `r`.
fn x_down(rk: &Vec<usize>, n: usize, r: usize, g: usize) -> (b: bool)
    ensures b ==> rkf(rk@)(g as nat) + n <= r,
{
    g < rk.len() && rk[g] <= r && n <= r - rk[g]
}

fn x_tame_term(cx: &Cx, rk: &Vec<usize>, j: usize, b: &Body, t: &TerminatorKind) -> (r: bool)
    requires cx_ok(*cx), j < cx.m.insts@.len(), cx.m.insts@[j as int].body == Some(*b), j < rk@.len(),
    ensures r ==> tame_term(*cx.m, *cx.w, rkf(rk@), *b, j as nat, *t),
{
    match t {
        TerminatorKind::Call { func, target, .. } => {
            let f = match x_oper(cx, b, func) { Ok(f) => f, Err(_) => return false };
            if !matches!(t_rigid(cx.m, cx.tb, f), Some(RigidTy::FnDef(_, _))) { return false; }
            let g = match ix_calls(cx.m, cx.tb, f) { Some(k) => match cx.m.calls[k].resolved { Some(id) => match t_inst_idx(cx.m, cx.tb, id) { Some(g) => g, None => return false }, None => return false }, None => return false };
            if g >= cx.m.insts.len() { return false; }
            let x = &cx.m.insts[g];
            !matches!(x.kind, InstanceKind::Virtual { .. }) && (x_panics(x) && target.is_none() || x_leaf_of(x).is_none() && x_down(rk, b.locals.len(), rk[j], g))
        },
        TerminatorKind::Drop { place, .. } => {
            let q = match x_place(cx, b, place) { Ok(q) => q, Err(_) => return false };
            if matches!(t_rigid(cx.m, cx.tb, q.ty), Some(RigidTy::Dynamic(_, _))) { return false; }
            match t_drop_row(cx.m, cx.tb, q.ty) {
                Some(d) => d.empty || match t_inst_idx(cx.m, cx.tb, d.glue) { Some(g) => x_down(rk, b.locals.len(), rk[j], g), None => false },
                None => false,
            }
        },
        _ => true,
    }
}

fn x_locals_small(cx: &Cx, b: &Body) -> (r: bool)
    requires cx_ok(*cx),
    ensures r ==> locals_small(*cx.m, *b),
{
    for i in 0..b.locals.len()
        invariant cx_ok(*cx), forall|k: int| 0 <= k < i ==> (szal(*cx.m, (#[trigger] b.locals@[k]).ty) matches Some((z, al)) && small(z, al)),
    {
        match x_szal(cx, b.locals[i].ty) { Some((z, al)) => if !x_small(z, al) { return false; }, None => return false }
    }
    true
}

fn x_tame_fn(cx: &Cx, rk: &Vec<usize>, j: usize) -> (r: bool)
    requires cx_ok(*cx), fn_ok(*cx.m, *cx.w, j as nat),
    ensures r ==> tame_fn(*cx.m, *cx.w, rkf(rk@), j as nat),
{
    if j >= cx.m.insts.len() || j >= rk.len() || j >= cx.w.rs.len() { return false; }
    let b = match &cx.m.insts[j].body { Some(b) => b, None => return false };
    if b.locals.len() > rk[j] || !x_locals_small(cx, b) { return false; }
    let rs = &cx.w.rs[j];
    if rs.len() > b.blocks.len() { return false; }
    for k in 0..rs.len()
        invariant cx_ok(*cx), j < cx.m.insts@.len(), j < rk@.len(), j < cx.w.rs@.len(), cx.m.insts@[j as int].body == Some(*b), *rs == cx.w.rs@[j as int], rs@.len() <= b.blocks@.len(),
            forall|i: nat| i < k && #[trigger] rb(*cx.w, j as nat, i) ==> tame_term(*cx.m, *cx.w, rkf(rk@), *b, j as nat, b.blocks@[i as int].terminator.kind),
    {
        if rs[k] && !x_tame_term(cx, rk, j, b, &b.blocks[k].terminator.kind) { return false; }
    }
    true
}

fn x_tame(cx: &Cx, rk: &Vec<usize>) -> (r: bool)
    requires cx_ok(*cx), crate::sem_eff_ok::closed(*cx.m, *cx.w),
    ensures r ==> tame(*cx.m, *cx.w, rkf(rk@)),
{
    for j in 0..cx.w.s.len()
        invariant cx_ok(*cx), crate::sem_eff_ok::closed(*cx.m, *cx.w), forall|k: nat| k < j && #[trigger] on(cx.w.s@, k) ==> tame_fn(*cx.m, *cx.w, rkf(rk@), k),
    {
        if cx.w.s[j] {
            proof { assert(on(cx.w.s@, j as nat)); }
            if !x_tame_fn(cx, rk, j) { return false; }
        }
    }
    true
}

// ------------------------------------------------------------------ together

/// `insts[i]` is in both subsets, `n` locals and globals are enough for a call of it, and the globals fit.
pub open spec fn ready(m: MirCrate, pol: CallPolicy, k: Both, rk: Seq<usize>, full: Wit, i: nat) -> bool {
    both(m, pol, k, i) && tame(m, k.w, rkf(rk)) && globs_fit(m, full) && room_for(m, rk, i) < 0xffff_fffe
}

pub open spec fn room_for(m: MirCrate, rk: Seq<usize>, i: nat) -> nat { m.allocs@.len() + rkf(rk)(i) }

/// **An environment for `insts[i]`**: a call from the start of memory never lacks an address.
pub proof fn thm_env(m: MirCrate, pol: CallPolicy, k: Both, rk: Seq<usize>, full: Wit, i: nat, vs: Seq<EV>) -> (e: EEnv)
    requires ready(m, pol, k, rk, full, i), cls(m, k.w, vs),
    ensures e.strict && e.num is None && gives(e) && glob_ok(m, e) && globs_read(m, e) && ample(m, e, i, vs, at0(m, e)),
{
    let n = room_for(m, rk, i);
    let e = env0(n);
    lemma_env(m, full, n);
    lemma_glob_mem(m, k.w, e);
    let st = at0(m, e);
    assert forall|q: nat| !(#[trigger] eff_run(m, e, i, vs, st.mem, st.io, q) matches EOut::Stop(Er::Env, _)) by { thm_room(m, k.w, rkf(rk), e, i, vs, st.mem, st.io, n, q); }
    e
}

/// Some closed sets are those of `ready`.
pub open spec fn can(m: MirCrate, pol: CallPolicy, rk: Seq<usize>, i: nat) -> bool { exists|k: Both, full: Wit| ready(m, pol, k, rk, full, i) }

/// **The check.** `w` and `rk` are found by a search that nothing rests on.
pub fn x_ready(m: &MirCrate, pol: &Policy, w: &Wit, rk: &Vec<usize>, i: usize) -> (r: bool)
    ensures r ==> can(*m, cpol(*pol), rk@, i as nat),
{
    // the layouts, the constants, and `sem`'s side
    let c = match crate::sem_eff_xt::x_cx(m, XEnv { globs: Vec::new(), base: 0, lim: 0, script: Vec::new(), strict: true, num: false }) { Some(x) => x, None => return false };
    if !x_const_mem(m) || !x_lay(&c) { return false; }
    let (s, rs) = match x_plain_set(&c, pol, i) { Some(x) => x, None => return false };
    // `sem_eff`'s side, and the ranks
    let cx = match x_cx(m, &c.tb, w) { Some(x) => x, None => return false };
    if !x_on(&w.s, i) || !x_closed(&cx) || !x_tame(&cx, rk) { return false; }
    if i >= rk.len() || m.allocs.len() >= 0x4000_0000 || rk[i] >= 0x4000_0000 { return false; }
    // the globals
    let full = all_on(m, c.tb.insts.len());
    let cf = match x_cx(m, &c.tb, &full) { Some(x) => x, None => return false };
    if !x_globs_fit(&cf) { return false; }
    proof { assert(ready(*m, cpol(*pol), Both { s: s@, rs: rs@, w: *w }, rk@, full, i as nat)); }
    true
}

/// `insts[i]` takes one integer, of type `a`, and returns one, of type `b`.
pub fn x_int_fn(m: &MirCrate, i: usize, a: &IntTy, b: &IntTy) -> (r: bool)
    ensures r ==> int_fn(*m, i as nat, *a, *b),
{
    let c = match crate::sem_eff_xt::x_cx(m, XEnv { globs: Vec::new(), base: 0, lim: 0, script: Vec::new(), strict: true, num: false }) { Some(c) => c, None => return false };
    let d = match t_inst_body(c.m, &c.tb, i) { Some(d) => d, None => return false };
    d.arg_count == 1 && d.locals.len() > 1 && match (crate::sem_eff_xt::x_prim(&c, d.locals[1].ty), crate::sem_eff_xt::x_prim(&c, d.locals[0].ty)) { (Some(x), Some(y)) => x_same_int(&x, a) && x_same_int(&y, b), _ => false }
}

} // verus!
