//! **No run of a closed witness meets a construct without a meaning**: statements, frames, calls, terminators, steps, and
//! the theorems `thm_run_ok`, `thm_eff_run_ok` and `thm_prog_ok`, for every environment, `strict` or not.
#[cfg(verus_keep_ghost)]
use crate::look::lemma_find_spec;
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{adt_row, drop_row, find, inst_idx, layout, offs_of, rigid, tfuel};
#[allow(unused_imports)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ev::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_leaf::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ok::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_okp::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_okr::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_run::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ statements

/// A step of a frame of `b` keeps the memory clean and, of the frame, all but its locals.
pub open spec fn sk(m: MirCrate, w: Wit, b: Body, mem: Mem, fr: EFr, r: Result<(Mem, EFr), Er>) -> bool {
    nu(r) && (r matches Ok((m1, f1)) ==> minv(m, w, m1) && m1.objs.len() >= mem.objs.len() && lg(m, b, m1, f1.locs) && f1.inst == fr.inst && f1.next == fr.next && f1.bb == fr.bb && f1.dest == fr.dest)
}

proof fn lemma_live(m: MirCrate, w: Wit, e: EEnv, b: Body, mem: Mem, fr: EFr, x: nat)
    requires minv(m, w, mem), lg(m, b, mem, fr.locs), sig_st(m, w, b), x < b.locals@.len(),
    ensures sk(m, w, b, mem, fr, live(m, e, b, mem, fr, x)),
{
    let (z, al) = szal(m, b.locals@[x as int].ty)->Some_0;
    let m0 = kill(mem, fr.locs[x as int]);
    lemma_kill(m, w, mem, fr.locs[x as int]);
    lemma_new_obj(m, w, m0, (e.stack)(mshape(m0), z, al), z, al, OKind::Stack, blank(z));
}

proof fn lemma_assign(m: MirCrate, w: Wit, e: EEnv, b: Body, mem: Mem, fr: EFr, p: Place, rv: Rvalue)
    requires nd_ok(m, w), minv(m, w, mem), lg(m, b, mem, fr.locs), stmt_st(m, w, b, StatementKind::Assign(p, rv)),
    ensures nu(assign(m, e, b, mem, fr, p, rv)), assign(m, e, b, mem, fr, p, rv) matches Ok(m1) ==> minv(m, w, m1) && m1.objs.len() == mem.objs.len(),
{
    lemma_place(m, w, e, b, mem, fr, p);
    if let Ok(pl) = place(m, e, b, mem, fr, p) {
        lemma_rval(m, w, e, b, mem, fr, rv, pl.ty);
        if let Ok(bs) = rval(m, e, b, mem, fr, rv, pl.ty) { lemma_set(m, w, e, mem, pl, bs); }
    }
}

proof fn lemma_set_discr(m: MirCrate, w: Wit, e: EEnv, b: Body, mem: Mem, fr: EFr, p: Place, k: nat)
    requires nd_ok(m, w), minv(m, w, mem), lg(m, b, mem, fr.locs),
        place_st(m, w, b, p) matches Some(q) && !q.meta && szal(m, q.ty) is Some && act_st(m, q.ty) && k < adt_row(m, q.ty)->Some_0.variants@.len(),
    ensures nu(set_discr(m, e, b, mem, fr, p, k)), set_discr(m, e, b, mem, fr, p, k) matches Ok(m1) ==> minv(m, w, m1) && m1.objs.len() == mem.objs.len(),
{
    lemma_place(m, w, e, b, mem, fr, p);
    if let Ok(pl) = place(m, e, b, mem, fr, p) {
        let (n, al) = szal(m, pl.ty)->Some_0;
        lemma_load(m, w, e.strict, mem, pl.p, n, al);
        if let Ok(bs) = load(e.strict, mem, pl.p, n, al) {
            lemma_set_tag(m, w, pl.ty, k, bs);
            if let Ok(x) = set_tag(m, pl.ty, k, bs) { lemma_set(m, w, e, mem, pl, x); }
        }
    }
}

proof fn lemma_copy_no(m: MirCrate, w: Wit, e: EEnv, b: Body, mem: Mem, fr: EFr, c: CopyNonOverlapping)
    requires nd_ok(m, w), minv(m, w, mem), lg(m, b, mem, fr.locs), oper_st(m, w, b, c.count) is Some, oper_st(m, w, b, c.dst) matches Some(d) && psz(m, d),
        oper_st(m, w, b, c.src) matches Some(s) && psz(m, s) && (pointee(m, s) matches Some(t) && szal(m, t) is Some),
    ensures nu(copy_no(m, e, b, mem, fr, c)), copy_no(m, e, b, mem, fr, c) matches Ok(m1) ==> minv(m, w, m1) && m1.objs.len() == mem.objs.len(),
{
    lemma_oper(m, w, e, b, mem, fr, c.src);
    lemma_oper(m, w, e, b, mem, fr, c.dst);
    lemma_oper(m, w, e, b, mem, fr, c.count);
    if let (Ok(s), Ok(d), Ok(n)) = (oper(m, e, b, mem, fr, c.src), oper(m, e, b, mem, fr, c.dst), oper(m, e, b, mem, fr, c.count)) {
        lemma_split_ptr(m, w, s.bs);
        lemma_split_ptr(m, w, d.bs);
        if let (Ok(p), Ok(q), Ok(k)) = (ptr_arg(s), ptr_arg(d), num_arg(n)) { lemma_copy_mem(m, w, e, mem, pointee(m, s.ty)->Some_0, p, q, k, true); }
    }
}

/// **Statements.**
pub proof fn lemma_stmt(m: MirCrate, w: Wit, e: EEnv, b: Body, mem: Mem, fr: EFr, s: StatementKind)
    requires nd_ok(m, w), minv(m, w, mem), lg(m, b, mem, fr.locs), sig_st(m, w, b), stmt_st(m, w, b, s),
    ensures sk(m, w, b, mem, fr, stmt(m, e, b, mem, fr, s)),
{
    hide(rval_st);
    hide(copy_no);
    hide(set_discr);
    hide(assign);
    hide(live);
    hide(nd_ok);
    hide(sig_st);
    match s {
        StatementKind::Assign(p, rv) => { lemma_assign(m, w, e, b, mem, fr, p, rv); },
        StatementKind::SetDiscriminant { place, variant_index } => { lemma_set_discr(m, w, e, b, mem, fr, place, variant_index as nat); },
        StatementKind::StorageLive(x) => { lemma_live(m, w, e, b, mem, fr, x as nat); },
        StatementKind::StorageDead(x) => { lemma_kill(m, w, mem, fr.locs[x as int]); },
        StatementKind::Intrinsic(NonDivergingIntrinsic::Assume(x)) => { lemma_oper(m, w, e, b, mem, fr, x); },
        StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(c)) => { lemma_copy_no(m, w, e, b, mem, fr, c); },
        _ => {},
    }
}

pub proof fn lemma_stmts(m: MirCrate, w: Wit, e: EEnv, b: Body, mem: Mem, fr: EFr, ss: Seq<Statement>, n: nat)
    requires nd_ok(m, w), minv(m, w, mem), lg(m, b, mem, fr.locs), sig_st(m, w, b), n <= ss.len(),
        forall|i: int| 0 <= i < ss.len() ==> stmt_st(m, w, b, (#[trigger] ss[i]).kind),
    ensures sk(m, w, b, mem, fr, stmts(m, e, b, mem, fr, ss, n)),
    decreases n,
{
    if n > 0 {
        lemma_stmts(m, w, e, b, mem, fr, ss, (n - 1) as nat);
        if let Ok((m1, f1)) = stmts(m, e, b, mem, fr, ss, (n - 1) as nat) { lemma_stmt(m, w, e, b, m1, f1, ss[n - 1].kind); }
    }
}

// ------------------------------------------------------------------ frames

pub open spec fn body_at(m: MirCrate, j: nat) -> Body { m.insts@[j as int].body->Some_0 }

/// A result goes to a sized place.
pub open spec fn thin(d: Option<Pl>) -> bool { d matches Some(p) ==> p.meta is None }

/// A frame of an instance of the witness, at a reachable block.
pub open spec fn fok(m: MirCrate, w: Wit, mem: Mem, f: EFr) -> bool { on(w.s@, f.inst) && rb(w, f.inst, f.bb) && lg(m, body_at(m, f.inst), mem, f.locs) && thin(f.dest) }

/// Frame `i` returns to a reachable block of the frame below it.
pub open spec fn link(w: Wit, stk: Seq<EFr>, i: int) -> bool { stk[i].next matches Some(k) ==> rb(w, stk[i - 1].inst, k) }

/// **What a run keeps**: clean memory, and frames of the witness.
pub open spec fn ci(m: MirCrate, w: Wit, mem: Mem, stk: Seq<EFr>) -> bool {
    &&& stk.len() > 0 && minv(m, w, mem)
    &&& forall|i: int| 0 <= i < stk.len() ==> fok(m, w, mem, #[trigger] stk[i])
    &&& forall|i: int| 1 <= i < stk.len() ==> #[trigger] link(w, stk, i)
}

/// The outcome is not a construct without a meaning.
pub open spec fn od(o: EOut) -> bool { !(o matches EOut::Stop(r, _) && r is Unsup) }

pub open spec fn sg(m: MirCrate, w: Wit, s: St) -> bool { match s { St::Go(c) => ci(m, w, c.mem, c.stk), St::Halt(o) => od(o) } }

/// The stack of `c` with its last frame as `fr`.
pub open spec fn top(c: Cfg, fr: EFr) -> Seq<EFr> { c.stk.update(c.stk.len() - 1, fr) }

/// More objects and another last frame of the same instance.
pub proof fn lemma_ci(m: MirCrate, w: Wit, mem: Mem, stk: Seq<EFr>, m1: Mem, f1: EFr)
    requires ci(m, w, mem, stk), minv(m, w, m1), m1.objs.len() >= mem.objs.len(), fok(m, w, m1, f1), f1.inst == stk.last().inst, f1.next == stk.last().next,
    ensures ci(m, w, m1, stk.update(stk.len() - 1, f1)),
{
    let s1 = stk.update(stk.len() - 1, f1);
    assert forall|i: int| 0 <= i < s1.len() implies fok(m, w, m1, #[trigger] s1[i]) by { assert(fok(m, w, mem, stk[i])); }
    assert forall|i: int| 1 <= i < s1.len() implies #[trigger] link(w, s1, i) by { assert(link(w, stk, i)); }
}

proof fn lemma_at(m: MirCrate, w: Wit, c: Cfg, mem: Mem, m1: Mem, fr: EFr, k: nat)
    requires c.stk.len() > 0, ci(m, w, mem, top(c, fr)), minv(m, w, m1), m1.objs.len() >= mem.objs.len(), rb(w, fr.inst, k),
    ensures sg(m, w, at(c, m1, fr, k)),
{
    let f1 = EFr { bb: k, ..fr };
    assert(fok(m, w, mem, top(c, fr).last()));
    lemma_ci(m, w, mem, top(c, fr), m1, f1);
    assert(top(c, fr).update(c.stk.len() - 1, f1) =~= top(c, f1));
}

/// Arguments of clean bytes.
pub open spec fn cls(m: MirCrate, w: Wit, vs: Seq<EV>) -> bool { forall|i: int| 0 <= i < vs.len() ==> cl(m, w, (#[trigger] vs[i]).bs) }

proof fn lemma_build_cl(m: MirCrate, w: Wit, os: Seq<MachineSize>, vs: Seq<EV>, n: nat, k: nat)
    requires cls(m, w, vs),
    ensures build(os, vs, n, k) matches Ok(x) ==> cl(m, w, x),
    decreases k,
{
    if k > 0 && k <= vs.len() {
        lemma_build_cl(m, w, os, vs, n, (k - 1) as nat);
        if let (Ok(acc), Some(o)) = (build(os, vs, n, (k - 1) as nat), off_at(os, (k - 1) as nat)) { lemma_cl_over(m, w, acc, o, vs[k - 1].bs); }
    }
}

proof fn lemma_params(m: MirCrate, w: Wit, b: Body, vs: Seq<EV>)
    requires sig_st(m, w, b), cls(m, w, vs),
    ensures nu(params(m, b, vs)), params(m, b, vs) matches Ok(ps) ==> cls(m, w, ps),
{
    if let Some(l) = b.spread_arg {
        if l <= vs.len() + 1 {
            let t = b.locals@[l as int].ty;
            let rest = vs.subrange(l - 1, vs.len() as int);
            let os = offs_of(layout(m, t)->Some_0.fields)->Some_0;
            lemma_build_cl(m, w, os, rest, szal(m, t)->Some_0.0, rest.len());
        }
    }
}

proof fn lemma_param_bytes(m: MirCrate, w: Wit, b: Body, vs: Seq<EV>, n: nat)
    requires nd_ok(m, w), sig_st(m, w, b), cls(m, w, vs), n <= vs.len(), n <= b.arg_count,
    ensures nu(param_bytes(m, b, vs, n)), param_bytes(m, b, vs, n) matches Ok(a) ==> forall|i: int| 0 <= i < a.len() ==> cl(m, w, #[trigger] a[i]),
    decreases n,
{
    if n > 0 {
        lemma_param_bytes(m, w, b, vs, (n - 1) as nat);
        let t = b.locals@[n as int].ty;
        assert(rank(w, t) > 0);
        if sz(m, t) == Some(vs[n - 1].bs.len()) { lemma_norm(m, w, t, vs[n - 1].bs, tfuel(m)); }
    }
}

proof fn lemma_new_locals(m: MirCrate, w: Wit, e: EEnv, mem: Mem, b: Body, args: Seq<Seq<AB>>, n: nat)
    requires minv(m, w, mem), sig_st(m, w, b), n <= b.locals@.len(), forall|i: int| 0 <= i < args.len() ==> cl(m, w, #[trigger] args[i]),
    ensures nu(new_locals(m, e, mem, b, args, n)), new_locals(m, e, mem, b, args, n) matches Ok((m1, ls)) ==> minv(m, w, m1) && m1.objs.len() >= mem.objs.len() && ls.len() == n
        && forall|i: int| 0 <= i < ls.len() ==> m.allocs@.len() <= #[trigger] ls[i] < m1.objs.len(),
    decreases n,
{
    if n > 0 {
        lemma_new_locals(m, w, e, mem, b, args, (n - 1) as nat);
        assert(szal(m, b.locals@[n - 1].ty) is Some);
        if let Ok((m1, ls)) = new_locals(m, e, mem, b, args, (n - 1) as nat) {
            let (z, al) = szal(m, b.locals@[n - 1].ty)->Some_0;
            let bs = init_bytes(args, (n - 1) as nat, z);
            assert(cl(m, w, bs));
            lemma_new_obj(m, w, m1, (e.stack)(mshape(m1), z, al), z, al, OKind::Stack, bs);
        }
    }
}

pub proof fn lemma_enter(m: MirCrate, w: Wit, e: EEnv, mem: Mem, j: nat, vs: Seq<EV>, dest: Option<Pl>, next: Option<nat>)
    requires nd_ok(m, w), minv(m, w, mem), on(w.s@, j), fn_ok(m, w, j), cls(m, w, vs), thin(dest),
    ensures nu(enter(m, e, mem, j, body_at(m, j), vs, dest, next)),
        enter(m, e, mem, j, body_at(m, j), vs, dest, next) matches Ok((m1, f)) ==> minv(m, w, m1) && m1.objs.len() >= mem.objs.len() && fok(m, w, m1, f) && f.inst == j && f.next == next,
{
    let b = body_at(m, j);
    lemma_params(m, w, b, vs);
    if let Ok(ps) = params(m, b, vs) {
        if ps.len() == b.arg_count {
            lemma_param_bytes(m, w, b, ps, ps.len());
            if let Ok(args) = param_bytes(m, b, ps, ps.len()) { lemma_new_locals(m, w, e, mem, b, args, b.locals@.len()); }
        }
    }
}

// ------------------------------------------------------------------ calls

/// A call of an instance of the witness.
proof fn lemma_call_fn(m: MirCrate, w: Wit, e: EEnv, c: Cfg, mem: Mem, fr: EFr, t: Tgt, dest: Option<Pl>, next: Option<nat>)
    requires crate::sem_eff_ok::closed(m, w), c.stk.len() > 0, ci(m, w, mem, top(c, fr)), on(w.s@, t.j), cls(m, w, t.vs), thin(dest), next matches Some(k) ==> rb(w, fr.inst, k),
    ensures sg(m, w, call(m, e, c, mem, fr, t, dest, next)),
{
    assert(fn_ok(m, w, t.j));
    lemma_enter(m, w, e, mem, t.j, t.vs, dest, next);
    if let Ok((m1, f1)) = enter(m, e, mem, t.j, body_at(m, t.j), t.vs, dest, next) {
        let s0 = top(c, fr);
        let s1 = s0.push(f1);
        assert forall|i: int| 0 <= i < s1.len() implies fok(m, w, m1, #[trigger] s1[i]) by { if i < s0.len() { assert(fok(m, w, mem, s0[i])); } }
        assert forall|i: int| 1 <= i < s1.len() implies #[trigger] link(w, s1, i) by { if i < s0.len() { assert(link(w, s0, i)); } }
    }
}

/// A leaf call.
proof fn lemma_call_leaf(m: MirCrate, w: Wit, e: EEnv, c: Cfg, mem: Mem, fr: EFr, t: Tgt, l: Leaf, ts: Seq<Ty>, d: Pl, next: Option<nat>)
    requires nd_ok(m, w), c.stk.len() > 0, ci(m, w, mem, top(c, fr)), t.j < m.insts@.len(), leaf_of(m.insts@[t.j as int]) == Some(l), vgs(m, w, t.vs, ts),
        leaf_st(m, w, l, ty_arg(t.g), ts, d.ty), d.meta is None, next matches Some(k) ==> rb(w, fr.inst, k),
    ensures sg(m, w, call(m, e, c, mem, fr, t, Some(d), next)),
{
    lemma_leaf(m, w, e, mem, c.io, l, t.g, t.vs, ts, d.ty);
    if let LRes::Val(m1, io, bs) = leaf(m, e, mem, c.io, l, t.g, t.vs, d.ty) {
        lemma_set(m, w, e, m1, d, bs);
        if let (Some(k), Ok(m2)) = (next, set(m, e, m1, d, bs)) { lemma_at(m, w, Cfg { io, ..c }, mem, m2, fr, k); }
    }
}

proof fn lemma_fun_at(m: MirCrate, w: Wit, e: EEnv, p: PV)
    requires fp_ok(m, w), pok(m, w, p.prov),
    ensures nu(fun_at(m, e, p)), fun_at(m, e, p) matches Ok(j) ==> on(w.s@, j),
{
}

proof fn lemma_devirt(m: MirCrate, w: Wit, e: EEnv, mem: Mem, idx: nat, vs: Seq<EV>)
    requires fp_ok(m, w), minv(m, w, mem), cls(m, w, vs), vs.len() > 0, vs[0].bs.len() == 16,
    ensures nu(devirt(m, e, mem, idx, vs)), devirt(m, e, mem, idx, vs) matches Ok((j, us)) ==> on(w.s@, j) && cls(m, w, us),
{
    lemma_split_ptr(m, w, vs[0].bs);
    lemma_cl_part(m, w, vs[0].bs, 0, 8);
    if let Ok((_, Some(vt))) = split_ptr(vs[0].bs) {
        lemma_vt_word(m, w, mem, vt, idx);
        if let Ok(f) = vt_word(mem, vt, idx) { lemma_fun_at(m, w, e, f); }
    }
}

/// The arguments as the callee takes them have clean bytes, as many as their types.
pub proof fn lemma_untuple(m: MirCrate, w: Wit, x: Inst, vs: Seq<EV>, ts: Seq<Ty>)
    requires vgs(m, w, vs, ts), rust_call(x), flat_st(m, x, ts) is Some,
    ensures vs.len() > 0, untuple(m, vs.last()) matches Ok(r) && ({
        let (us, fs) = (flat_st(m, x, ts)->Some_0, vs.drop_last() + r);
        cls(m, w, fs) && us.len() == fs.len() && (us.len() > 0 ==> sz(m, us[0]) == Some(fs[0].bs.len()))
    }),
{
    let v = vs.last();
    assert(vg(m, w, vs[vs.len() - 1], ts[ts.len() - 1]));
    let r = untuple(m, v)->Ok_0;
    let us = rigid(m, v.ty)->Some_0->Tuple_0@;
    let os = offs_of(layout(m, v.ty)->Some_0.fields)->Some_0;
    let fs = vs.drop_last() + r;
    assert forall|k: int| 0 <= k < us.len() implies cl(m, w, (#[trigger] r[k]).bs) && sz(m, us[k]) == Some(r[k].bs.len()) by {
        assert(szal(m, us[k]) is Some);
        lemma_cl_part(m, w, v.bs, off_at(os, k as nat)->Some_0, szal(m, us[k])->Some_0.0);
    }
    assert forall|k: int| 0 <= k < fs.len() implies cl(m, w, (#[trigger] fs[k]).bs) by { if k < vs.len() - 1 { assert(vg(m, w, vs[k], ts[k])); } else { assert(fs[k] == r[k - (vs.len() - 1)]); } }
    if fs.len() > 0 { if vs.len() > 1 { assert(vg(m, w, vs[0], ts[0])); } else { assert(fs[0] == r[0]); } }
}

/// A call of a function item.
proof fn lemma_call_def(m: MirCrate, w: Wit, e: EEnv, c: Cfg, mem: Mem, fr: EFr, f: EV, vs: Seq<EV>, ts: Seq<Ty>, d: Pl, next: Option<nat>)
    requires crate::sem_eff_ok::closed(m, w), c.stk.len() > 0, ci(m, w, mem, top(c, fr)), vgs(m, w, vs, ts), call_st(m, w, f.ty, ts, d.ty, next is Some), d.meta is None,
        next matches Some(k) ==> rb(w, fr.inst, k), rigid(m, f.ty) matches Some(RigidTy::FnDef(_, _)),
    ensures nu(target_of(m, e, mem, f, vs)), target_of(m, e, mem, f, vs) matches Ok(t) ==> sg(m, w, call(m, e, c, mem, fr, t, Some(d), next)),
{
    let k = find(m.calls@, |r: Call| r.fn_ty == f.ty)->Some_0;
    let row = m.calls@[k as int];
    let j = inst_idx(m, row.resolved->Some_0)->Some_0;
    let x = m.insts@[j as int];
    let us = flat_st(m, x, ts)->Some_0;
    lemma_inst_idx(m, row.resolved->Some_0);
    if rust_call(x) { lemma_untuple(m, w, x, vs, ts); }
    let fs = if rust_call(x) { vs.drop_last() + untuple(m, vs.last())->Ok_0 } else { vs };
    assert(cls(m, w, fs)) by { if !rust_call(x) { assert forall|i: int| 0 <= i < vs.len() implies cl(m, w, (#[trigger] vs[i]).bs) by { assert(vg(m, w, vs[i], ts[i])); } } }
    if let InstanceKind::Virtual { idx } = x.kind {
        if !rust_call(x) { assert(vg(m, w, vs[0], ts[0])); }
        lemma_devirt(m, w, e, mem, idx as nat, fs);
        if let Ok((i, f1)) = devirt(m, e, mem, idx as nat, fs) { lemma_call_fn(m, w, e, c, mem, fr, Tgt { j: i, vs: f1, g: Some(row.args) }, Some(d), next); }
    } else {
        let t = Tgt { j, vs: fs, g: Some(row.args) };
        assert(target_of(m, e, mem, f, vs) == Ok::<Tgt, Er>(t));
        if !(panics(x) && next is None) {
            match leaf_of(x) {
                Some(l) => { lemma_call_leaf(m, w, e, c, mem, fr, t, l, ts, d, next); },
                None => { lemma_call_fn(m, w, e, c, mem, fr, t, Some(d), next); },
            }
        }
    }
}

proof fn lemma_inst_idx(m: MirCrate, id: usize)
    ensures inst_idx(m, id) matches Some(j) ==> j < m.insts@.len(),
{
    broadcast use lemma_find_spec;
}

/// A call through a fn pointer.
proof fn lemma_call_ptr(m: MirCrate, w: Wit, e: EEnv, c: Cfg, mem: Mem, fr: EFr, f: EV, vs: Seq<EV>, ts: Seq<Ty>, d: Pl, next: Option<nat>)
    requires crate::sem_eff_ok::closed(m, w), c.stk.len() > 0, ci(m, w, mem, top(c, fr)), vgs(m, w, vs, ts), call_st(m, w, f.ty, ts, d.ty, next is Some), d.meta is None, cl(m, w, f.bs),
        next matches Some(k) ==> rb(w, fr.inst, k), rigid(m, f.ty) matches Some(RigidTy::FnPtr(_)),
    ensures nu(target_of(m, e, mem, f, vs)), target_of(m, e, mem, f, vs) matches Ok(t) ==> sg(m, w, call(m, e, c, mem, fr, t, Some(d), next)),
{
    lemma_dec_pv(m, w, f.bs);
    if let Some(p) = dec_pv(f.bs) {
        lemma_fun_at(m, w, e, p);
        if let Ok(j) = fun_at(m, e, p) {
            assert(cls(m, w, vs)) by { assert forall|i: int| 0 <= i < vs.len() implies cl(m, w, (#[trigger] vs[i]).bs) by { assert(vg(m, w, vs[i], ts[i])); } }
            let us = if rust_call(m.insts@[j as int]) { seq![EV { ty: f.ty, bs: seq![] }] + vs } else { vs };
            assert forall|i: int| 0 <= i < us.len() implies cl(m, w, (#[trigger] us[i]).bs) by { if us.len() != vs.len() { if i > 0 { assert(us[i] == vs[i - 1]); } } }
            lemma_call_fn(m, w, e, c, mem, fr, Tgt { j, vs: us, g: None }, Some(d), next);
        }
    }
}

pub proof fn lemma_drop(m: MirCrate, w: Wit, e: EEnv, c: Cfg, mem: Mem, fr: EFr, pl: Pl, q: SP, k: nat)
    requires crate::sem_eff_ok::closed(m, w), c.stk.len() > 0, ci(m, w, mem, top(c, fr)), pg(m, w, pl, q), drop_st(m, w, q), rb(w, fr.inst, k),
    ensures sg(m, w, drop(m, e, c, mem, fr, pl, k)),
{
    lemma_at(m, w, c, mem, mem, fr, k);
    lemma_cl_ptr(m, w, pl.p, pl.meta);
    lemma_cl_ptr(m, w, pl.p, None);
    if let Some(RigidTy::Dynamic(_, _)) = rigid(m, pl.ty) {
        let vt = pl.meta->Some_0;
        lemma_vt_word(m, w, mem, vt, 0);
        if let Ok(f) = vt_word(mem, vt, 0) {
            lemma_fun_at(m, w, e, f);
            if let Ok(j) = fun_at(m, e, f) { lemma_call_fn(m, w, e, c, mem, fr, Tgt { j, vs: seq![EV { ty: pl.ty, bs: enc_pv(pl.p) }], g: None }, None, Some(k)); }
        }
    } else {
        let d = drop_row(m, pl.ty)->Some_0;
        if !d.empty {
            let arg = EV { ty: pl.ty, bs: match pl.meta { Some(d) => enc_pv(pl.p) + enc_pv(d), None => enc_pv(pl.p) } };
            lemma_call_fn(m, w, e, c, mem, fr, Tgt { j: inst_idx(m, d.glue)->Some_0, vs: seq![arg], g: None }, None, Some(k));
        }
    }
}

proof fn lemma_kill_all(m: MirCrate, w: Wit, mem: Mem, ids: Seq<nat>, n: nat)
    requires minv(m, w, mem),
    ensures minv(m, w, kill_all(mem, ids, n)), kill_all(mem, ids, n).objs.len() == mem.objs.len(),
    decreases n,
{
    if n > 0 && n <= ids.len() { lemma_kill_all(m, w, mem, ids, (n - 1) as nat); lemma_kill(m, w, kill_all(mem, ids, (n - 1) as nat), ids[n - 1]); }
}

/// The stack after a return to block `k`.
pub open spec fn popped(c: Cfg, k: nat) -> Seq<EFr> { let s = c.stk.drop_last(); s.update(s.len() - 1, EFr { bb: k, ..s.last() }) }

proof fn lemma_pop(m: MirCrate, w: Wit, c: Cfg, mem: Mem, m2: Mem, fr: EFr, k: nat)
    requires c.stk.len() > 1, ci(m, w, mem, top(c, fr)), fr.next == Some(k), minv(m, w, m2), m2.objs.len() == mem.objs.len(),
    ensures ci(m, w, m2, popped(c, k)),
{
    let (s0, s2) = (top(c, fr), popped(c, k));
    assert(link(w, s0, s0.len() - 1));
    assert forall|i: int| 0 <= i < s2.len() implies fok(m, w, m2, #[trigger] s2[i]) by { assert(fok(m, w, mem, s0[i])); }
    assert forall|i: int| 1 <= i < s2.len() implies #[trigger] link(w, s2, i) by { assert(link(w, s0, i)); }
}

/// The result's place and value.
proof fn lemma_ret_val(m: MirCrate, w: Wit, e: EEnv, mem: Mem, fr: EFr)
    requires crate::sem_eff_ok::closed(m, w), minv(m, w, mem), fok(m, w, mem, fr),
    ensures loc_pl(body_at(m, fr.inst), mem, fr, 0) matches Ok(p0) && nu(get(m, e, mem, p0))
        && (get(m, e, mem, p0) matches Ok(v) ==> bg(m, w, body_at(m, fr.inst).locals@[0].ty, v.bs)),
{
    let b = body_at(m, fr.inst);
    assert(fn_ok(m, w, fr.inst));
    lemma_loc(m, w, b, mem, fr, 0);
    assert(rank(w, b.locals@[0].ty) > 0);
    lemma_get(m, w, e, mem, loc_pl(b, mem, fr, 0)->Ok_0);
}

/// Where a `Return` with the value `bs` goes, once the locals are dead (`m1`).
pub open spec fn ret_to(m: MirCrate, e: EEnv, c: Cfg, t0: Ty, bs: Seq<AB>, m1: Mem, fr: EFr) -> St {
    let m2 = match fr.dest { Some(d) => if d.ty != t0 { Err(Er::Ub(Uk::Abi)) } else { set(m, e, m1, d, bs) }, None => Ok(m1) };
    match (m2, fr.next) {
        (Ok(m2), Some(k)) => St::Go(Cfg { mem: m2, stk: popped(c, k), io: c.io }),
        (Err(r), _) => stop(c, r),
        (_, None) => stop(c, Er::Ub(Uk::Unreachable)),
    }
}

proof fn lemma_ret_to(m: MirCrate, w: Wit, e: EEnv, c: Cfg, t0: Ty, bs: Seq<AB>, mem: Mem, m1: Mem, fr: EFr)
    requires c.stk.len() > 1, ci(m, w, mem, top(c, fr)), minv(m, w, m1), m1.objs.len() == mem.objs.len(), bg(m, w, t0, bs), thin(fr.dest),
    ensures sg(m, w, ret_to(m, e, c, t0, bs, m1, fr)),
{
    if let Some(d) = fr.dest { if d.ty == t0 { lemma_set(m, w, e, m1, d, bs); } }
    if let Some(k) = fr.next {
        if fr.dest is None { lemma_pop(m, w, c, mem, m1, fr, k); }
        else if let Ok(m2) = set(m, e, m1, fr.dest->Some_0, bs) { if fr.dest->Some_0.ty == t0 { lemma_pop(m, w, c, mem, m2, fr, k); } }
    }
}

pub proof fn lemma_ret(m: MirCrate, w: Wit, e: EEnv, c: Cfg, mem: Mem, fr: EFr)
    requires crate::sem_eff_ok::closed(m, w), c.stk.len() > 0, ci(m, w, mem, top(c, fr)), fr.next == c.stk.last().next,
    ensures sg(m, w, ret(m, e, c, body_at(m, fr.inst), mem, fr)),
{
    hide(crate::sem_eff_ok::closed);
    hide(ci);
    hide(set);
    hide(get);
    hide(muts_ok);
    hide(kill_all);
    let b = body_at(m, fr.inst);
    let s0 = top(c, fr);
    assert(minv(m, w, mem) && fok(m, w, mem, fr)) by { reveal(ci); assert(fok(m, w, mem, s0[s0.len() - 1])); }
    lemma_ret_val(m, w, e, mem, fr);
    if let Ok(v) = get(m, e, mem, loc_pl(b, mem, fr, 0)->Ok_0) {
        let m1 = kill_all(mem, fr.locs, fr.locs.len());
        lemma_kill_all(m, w, mem, fr.locs, fr.locs.len());
        if c.stk.len() > 1 { lemma_ret_to(m, w, e, c, b.locals@[0].ty, v.bs, mem, m1, fr); }
    }
}

// ------------------------------------------------------------------ terminators

proof fn lemma_term_test(m: MirCrate, w: Wit, e: EEnv, c: Cfg, mem: Mem, fr: EFr, t: TerminatorKind)
    requires crate::sem_eff_ok::closed(m, w), c.stk.len() > 0, ci(m, w, mem, top(c, fr)), lg(m, body_at(m, fr.inst), mem, fr.locs), t is SwitchInt || t is Assert,
        term_st(m, w, body_at(m, fr.inst), fr.inst, t),
    ensures sg(m, w, term(m, e, c, body_at(m, fr.inst), mem, fr, t)),
{
    let b = body_at(m, fr.inst);
    if let TerminatorKind::SwitchInt { discr, targets } = t {
        lemma_oper(m, w, e, b, mem, fr, discr);
        if let Ok(v) = oper(m, e, b, mem, fr, discr) { if let Ok(x) = int_val(v.bs) { lemma_pick(w, fr.inst, targets, x); lemma_at(m, w, c, mem, mem, fr, pick(targets, x)); } }
    }
    if let TerminatorKind::Assert { cond, target, .. } = t { lemma_oper(m, w, e, b, mem, fr, cond); lemma_at(m, w, c, mem, mem, fr, target as nat); }
}

proof fn lemma_term_drop(m: MirCrate, w: Wit, e: EEnv, c: Cfg, mem: Mem, fr: EFr, t: TerminatorKind)
    requires crate::sem_eff_ok::closed(m, w), c.stk.len() > 0, ci(m, w, mem, top(c, fr)), lg(m, body_at(m, fr.inst), mem, fr.locs), t is Drop, term_st(m, w, body_at(m, fr.inst), fr.inst, t),
    ensures sg(m, w, term(m, e, c, body_at(m, fr.inst), mem, fr, t)),
{
    let b = body_at(m, fr.inst);
    if let TerminatorKind::Drop { place: p, target, .. } = t {
        lemma_place(m, w, e, b, mem, fr, p);
        if let Ok(pl) = place(m, e, b, mem, fr, p) { lemma_drop(m, w, e, c, mem, fr, pl, place_st(m, w, b, p)->Some_0, target as nat); }
    }
}

/// What a call evaluates.
pub proof fn lemma_operands(m: MirCrate, w: Wit, e: EEnv, b: Body, mem: Mem, fr: EFr, func: Operand, args: Seq<Operand>, dest: Place)
    requires nd_ok(m, w), minv(m, w, mem), lg(m, b, mem, fr.locs), oper_st(m, w, b, func) is Some, opers_st(m, w, b, args, args.len()) is Some, place_st(m, w, b, dest) is Some,
    ensures nu(oper(m, e, b, mem, fr, func)), oper(m, e, b, mem, fr, func) matches Ok(f) ==> f.ty == oper_st(m, w, b, func)->Some_0 && cl(m, w, f.bs),
        nu(opers(m, e, b, mem, fr, args, args.len())), opers(m, e, b, mem, fr, args, args.len()) matches Ok(vs) ==> vgs(m, w, vs, opers_st(m, w, b, args, args.len())->Some_0),
        nu(place(m, e, b, mem, fr, dest)), place(m, e, b, mem, fr, dest) matches Ok(d) ==> d.ty == place_st(m, w, b, dest)->Some_0.ty && (d.meta is Some) == place_st(m, w, b, dest)->Some_0.meta,
{
    lemma_oper(m, w, e, b, mem, fr, func);
    lemma_opers(m, w, e, b, mem, fr, args, args.len());
    lemma_place(m, w, e, b, mem, fr, dest);
}

/// A call of a value.
proof fn lemma_call_any(m: MirCrate, w: Wit, e: EEnv, c: Cfg, mem: Mem, fr: EFr, f: EV, vs: Seq<EV>, ts: Seq<Ty>, d: Pl, next: Option<nat>)
    requires crate::sem_eff_ok::closed(m, w), c.stk.len() > 0, ci(m, w, mem, top(c, fr)), vgs(m, w, vs, ts), call_st(m, w, f.ty, ts, d.ty, next is Some), d.meta is None, cl(m, w, f.bs),
        next matches Some(k) ==> rb(w, fr.inst, k),
    ensures nu(target_of(m, e, mem, f, vs)), target_of(m, e, mem, f, vs) matches Ok(t) ==> sg(m, w, call(m, e, c, mem, fr, t, Some(d), next)),
{
    if rigid(m, f.ty)->Some_0 is FnDef { lemma_call_def(m, w, e, c, mem, fr, f, vs, ts, d, next); } else { lemma_call_ptr(m, w, e, c, mem, fr, f, vs, ts, d, next); }
}

proof fn lemma_term_call(m: MirCrate, w: Wit, e: EEnv, c: Cfg, mem: Mem, fr: EFr, t: TerminatorKind)
    requires crate::sem_eff_ok::closed(m, w), c.stk.len() > 0, ci(m, w, mem, top(c, fr)), lg(m, body_at(m, fr.inst), mem, fr.locs), t is Call, term_st(m, w, body_at(m, fr.inst), fr.inst, t),
    ensures sg(m, w, term(m, e, c, body_at(m, fr.inst), mem, fr, t)),
{
    let b = body_at(m, fr.inst);
    if let TerminatorKind::Call { func, args, destination, target, .. } = t {
        let next = match target { Some(k) => Some(k as nat), None => None };
        lemma_operands(m, w, e, b, mem, fr, func, args@, destination);
        if let (Ok(f), Ok(vs), Ok(d)) = (oper(m, e, b, mem, fr, func), opers(m, e, b, mem, fr, args@, args@.len()), place(m, e, b, mem, fr, destination)) {
            lemma_call_any(m, w, e, c, mem, fr, f, vs, opers_st(m, w, b, args@, args@.len())->Some_0, d, next);
        }
    }
}

/// **Terminators.**
pub proof fn lemma_term(m: MirCrate, w: Wit, e: EEnv, c: Cfg, mem: Mem, fr: EFr, t: TerminatorKind)
    requires crate::sem_eff_ok::closed(m, w), c.stk.len() > 0, ci(m, w, mem, top(c, fr)), fr.next == c.stk.last().next, term_st(m, w, body_at(m, fr.inst), fr.inst, t),
    ensures sg(m, w, term(m, e, c, body_at(m, fr.inst), mem, fr, t)),
{
    let b = body_at(m, fr.inst);
    assert(fok(m, w, mem, top(c, fr)[c.stk.len() - 1]));
    match t {
        TerminatorKind::Goto { target } => { lemma_at(m, w, c, mem, mem, fr, target as nat); },
        TerminatorKind::SwitchInt { .. } | TerminatorKind::Assert { .. } => { lemma_term_test(m, w, e, c, mem, fr, t); },
        TerminatorKind::Return => { lemma_ret(m, w, e, c, mem, fr); },
        TerminatorKind::Drop { .. } => { lemma_term_drop(m, w, e, c, mem, fr, t); },
        TerminatorKind::Call { .. } => { lemma_term_call(m, w, e, c, mem, fr, t); },
        _ => {},
    }
}

proof fn lemma_pick(w: Wit, j: nat, t: SwitchTargets, v: u128)
    requires rb(w, j, t.otherwise as nat), forall|k: int| 0 <= k < t.branches@.len() ==> rb(w, j, (#[trigger] t.branches@[k]).1 as nat),
    ensures rb(w, j, pick(t, v)),
{
    broadcast use lemma_find_spec;
}

// ------------------------------------------------------------------ steps and runs

/// **One step** from frames of the witness stays in them and never meets a construct without a meaning.
pub proof fn lemma_step(m: MirCrate, w: Wit, e: EEnv, c: Cfg)
    requires crate::sem_eff_ok::closed(m, w), ci(m, w, c.mem, c.stk),
    ensures sg(m, w, step(m, e, c)),
{
    let fr = c.stk.last();
    assert(fok(m, w, c.mem, c.stk[c.stk.len() - 1]));
    assert(fn_ok(m, w, fr.inst));
    let b = body_at(m, fr.inst);
    let k = b.blocks@[fr.bb as int];
    assert(block_st(m, w, b, fr.inst, k));
    lemma_stmts(m, w, e, b, c.mem, fr, k.statements@, k.statements@.len());
    if let Ok((m1, f1)) = stmts(m, e, b, c.mem, fr, k.statements@, k.statements@.len()) {
        lemma_ci(m, w, c.mem, c.stk, m1, f1);
        lemma_term(m, w, e, c, m1, f1, k.terminator.kind);
    }
}

/// **Runs**: `n` steps from frames of a closed witness never end in `Er::Unsup`, whatever the environment answers.
pub proof fn thm_run_ok(m: MirCrate, w: Wit, e: EEnv, c: Cfg, n: nat)
    requires crate::sem_eff_ok::closed(m, w), ci(m, w, c.mem, c.stk),
    ensures !(run(m, e, c, n) matches EOut::Stop(r, _) && r is Unsup),
    decreases n,
{
    if n > 0 {
        lemma_step(m, w, e, c);
        if let St::Go(c1) = step(m, e, c) { thm_run_ok(m, w, e, c1, (n - 1) as nat); }
    }
}

/// **A call from outside** of an instance of a closed witness. The memory and the arguments name only what the witness has.
pub proof fn thm_eff_run_ok(m: MirCrate, w: Wit, e: EEnv, i: nat, vs: Seq<EV>, mem: Mem, io: Io, n: nat)
    requires crate::sem_eff_ok::closed(m, w), on(w.s@, i), minv(m, w, mem), cls(m, w, vs),
    ensures !(eff_run(m, e, i, vs, mem, io, n) matches EOut::Stop(r, _) && r is Unsup),
{
    assert(fn_ok(m, w, i));
    lemma_enter(m, w, e, mem, i, vs, None, None);
    if let Ok((m1, f)) = enter(m, e, mem, i, body_at(m, i), vs, None, None) { thm_run_ok(m, w, e, Cfg { mem: m1, stk: seq![f], io }, n); }
}

/// **The whole program** from an instance of a closed witness never meets a construct without a meaning.
pub proof fn thm_prog_ok(m: MirCrate, w: Wit, e: EEnv, i: nat, n: nat)
    requires crate::sem_eff_ok::closed(m, w), on(w.s@, i),
    ensures !(prog_run(m, e, i, n) matches EOut::Stop(r, _) && r is Unsup),
{
    lemma_glob_mem(m, w, e);
    thm_eff_run_ok(m, w, e, i, seq![], glob_mem(m, e), seq![], n);
}

} // verus!
