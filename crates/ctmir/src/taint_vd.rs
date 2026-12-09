//! The secret-reach check's verdict and pipeline (verified): the taint file's parser, the root
//! table, each dump's verdict, and `taint_pipeline` with `taint::taint_sound` in its ensures.
use crate::json::{bytes_eq, parse};
#[cfg(verus_keep_ghost)]
use crate::json_inj::jeq;
#[allow(unused_imports)]
use crate::json::*;
use crate::look::*;
use crate::lower::FnInfo;
use crate::lower_fn::{attrs_of, param_names, root_inst};
use crate::mir::*;
use crate::pipeline::{attrs_for, cat};
#[allow(unused_imports)]
use crate::pipeline::*;
use crate::policy::{decl_exec, ents_exec, has_exec, parse_manifests};
#[allow(unused_imports)]
use crate::policy::*;
#[allow(unused_imports)]
use crate::rel::*;
use crate::schema::decode;
#[allow(unused_imports)]
use crate::schema::*;
#[allow(unused_imports)]
use crate::sem::*;
#[allow(unused_imports)]
use crate::taint::*;
#[allow(unused_imports)]
use crate::taint_run::*;
use crate::taint_flow::kflow_x;
use crate::taint_dflow::{x_deep_ok, x_deep_all, XDeep};
#[allow(unused_imports)]
use crate::taint_dflow::*;
#[allow(unused_imports)]
use crate::taint_deep::*;
use crate::taint_kx::{kind_reach, tym_new, KX, TyM};
#[cfg(verus_keep_ghost)]
use crate::taint_kx::{kview, kx_ok, tym_ok};
#[cfg(verus_keep_ghost)]
use crate::taint_kind::k_closed;
#[cfg(verus_keep_ghost)]
use crate::taint_acc::a_closed;
#[allow(unused_imports)]
use crate::taint_x::*;
use crate::text::{copy, join_exec, put, put_clean};
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ the taint file

proof fn lemma_named_step(es: Seq<Seq<Seq<u8>>>, k: int)
    requires 0 <= k < es.len(),
    ensures forall|kind: Seq<u8>| #[trigger] named_of(es.subrange(0, k + 1), kind) == named_of(es.subrange(0, k), kind)
        + if es[k][0] == kind { seq![named_entry(es[k])] } else { Seq::<(Seq<u8>, Seq<u8>)>::empty() },
{
    assert(es.subrange(0, k + 1).drop_last() =~= es.subrange(0, k));
    assert(es.subrange(0, k + 1).last() == es[k]);
}

proof fn lemma_paths_step(es: Seq<Seq<Seq<u8>>>, k: int)
    requires 0 <= k < es.len(),
    ensures forall|kind: Seq<u8>| #[trigger] paths_of(es.subrange(0, k + 1), kind) == paths_of(es.subrange(0, k), kind)
        + if es[k][0] == kind { seq![path_of(es[k])] } else { Seq::<Seq<u8>>::empty() },
{
    assert(es.subrange(0, k + 1).drop_last() =~= es.subrange(0, k));
    assert(es.subrange(0, k + 1).last() == es[k]);
}

fn has_hash(l: &Vec<u8>) -> bool {
    let mut i: usize = 0;
    while i < l.len()
        decreases l.len() - i,
    {
        if l[i] == 35u8 { return true; }
        i += 1;
    }
    false
}

fn terr(n: usize, what: &[u8], line: &Vec<u8>) -> Vec<u8> {
    let mut e = Vec::new();
    put(&mut e, b"taint file line ");
    let d = crate::text::dec((if n < usize::MAX { n + 1 } else { n }) as u64);
    put(&mut e, d.as_slice());
    put(&mut e, b": ");
    put(&mut e, what);
    put(&mut e, b": ");
    put(&mut e, line.as_slice());
    e
}

/// `named_entry` of entry `e`.
fn named_x(e: &Vec<Vec<u8>>) -> (r: (Vec<u8>, Vec<u8>))
    requires e@.len() >= 3,
    ensures (r.0@, r.1@) == named_entry(views(e@)),
{
    let mut mid: Vec<Vec<u8>> = Vec::new();
    let mut k: usize = 1;
    while k < e.len() - 1
        invariant 1 <= k <= e@.len() - 1, e@.len() >= 3, views(mid@) == views(e@).subrange(1, k as int),
        decreases e.len() - k,
    {
        let ghost o = mid@;
        mid.push(copy(&e[k]));
        proof { lemma_views_push(o, mid@.last()); assert(views(e@).subrange(1, k + 1) =~= views(e@).subrange(1, k as int).push(e@[k as int]@)); }
        k += 1;
    }
    let p = join_exec(&mid, b" ");
    (p, copy(&e[e.len() - 1]))
}

/// **The taint file's parser.**
pub fn parse_taint(t: &[u8]) -> (r: Result<TPol, Vec<u8>>)
    ensures r matches Ok(tp) ==> tpol_of(t@, tp),
{
    let mut ms: Vec<Vec<u8>> = Vec::new();
    let mut tv: Vec<u8> = Vec::new();
    put(&mut tv, t);
    ms.push(tv);
    proof { assert(views(ms@) =~= seq![t@]); }
    let (es, at) = ents_exec(&ms);
    let ghost ev = es@.map_values(|e: Vec<Vec<u8>>| views(e@));
    let mut tp = TPol { sources: Vec::new(), publics: Vec::new(), excludes: Vec::new(), verdicts: Vec::new(), lengths: Vec::new(), freshes: Vec::new() };
    let mut k: usize = 0;
    while k < es.len()
        invariant k <= es@.len(), at@.len() == es@.len(), ev == es@.map_values(|e: Vec<Vec<u8>>| views(e@)), ev == all_ents(seq![t@]),
            forall|i: int| 0 <= i < es@.len() ==> (#[trigger] es@[i])@.len() > 0,
            forall|q: int| 0 <= q < k ==> tkind_ok(#[trigger] ev[q]),
            pv(tp.sources@) == named_of(ev.subrange(0, k as int), b"source"@),
            pv(tp.publics@) == named_of(ev.subrange(0, k as int), b"public"@),
            views(tp.excludes@) == paths_of(ev.subrange(0, k as int), b"exclude"@),
            views(tp.verdicts@) == paths_of(ev.subrange(0, k as int), b"verdict"@),
            pv(tp.lengths@) == named_of(ev.subrange(0, k as int), b"length"@),
            views(tp.freshes@) == paths_of(ev.subrange(0, k as int), b"fresh"@),
        decreases es.len() - k,
    {
        let e = &es[k];
        let line = &at[k].2;
        proof { lemma_named_step(ev, k as int); lemma_paths_step(ev, k as int); assert(ev[k as int] == views(e@)); assert(views(e@)[0] == e@[0]@); }
        if !has_hash(line) { return Err(terr(at[k].1, b"an entry without a # reason", line)); }
        let (ks, kp, kx) = (bytes_eq(e[0].as_slice(), b"source"), bytes_eq(e[0].as_slice(), b"public"), bytes_eq(e[0].as_slice(), b"exclude"));
        let kv = bytes_eq(e[0].as_slice(), b"verdict");
        let kl = bytes_eq(e[0].as_slice(), b"length");
        let kf = bytes_eq(e[0].as_slice(), b"fresh");
        proof {
            assert(b"exclude"@.len() == 7 && b"verdict"@.len() == 7 && b"source"@.len() == 6 && b"public"@.len() == 6 && b"length"@.len() == 6);
            assert(b"fresh"@.len() == 5);
        }
        if kx || kv || kf {
            if e.len() < 2 || (kx && kv) { return Err(terr(at[k].1, b"malformed exclude, verdict or fresh line", line)); }
            let mut rest: Vec<Vec<u8>> = Vec::new();
            let mut q: usize = 1;
            while q < e.len()
                invariant 1 <= q <= e@.len(), views(rest@) == views(e@).subrange(1, q as int),
                decreases e.len() - q,
            {
                let ghost o = rest@;
                rest.push(copy(&e[q]));
                proof { lemma_views_push(o, rest@.last()); assert(views(e@).subrange(1, q + 1) =~= views(e@).subrange(1, q as int).push(e@[q as int]@)); }
                q += 1;
            }
            let p = join_exec(&rest, b" ");
            proof { assert(views(e@).subrange(1, e@.len() as int) =~= views(e@).drop_first()); assert(p@ == path_of(ev[k as int])); }
            if kx {
                let ghost o = tp.excludes@;
                tp.excludes.push(p);
                proof {
                    lemma_views_push(o, tp.excludes@.last()); assert(tp.excludes@ == o.push(tp.excludes@.last()));
                    assert(ev[k as int][0] == b"exclude"@);
                }
            } else if kf {
                let ghost o = tp.freshes@;
                tp.freshes.push(p);
                proof {
                    lemma_views_push(o, tp.freshes@.last()); assert(tp.freshes@ == o.push(tp.freshes@.last()));
                    assert(ev[k as int][0] == b"fresh"@);
                }
            } else {
                let ghost o = tp.verdicts@;
                tp.verdicts.push(p);
                proof {
                    lemma_views_push(o, tp.verdicts@.last()); assert(tp.verdicts@ == o.push(tp.verdicts@.last()));
                    assert(ev[k as int][0] == b"verdict"@);
                }
            }
        } else if (ks || kp || kl) && !(ks && kp) && !(ks && kl) && !(kp && kl) {
            if e.len() < 3 { return Err(terr(at[k].1, b"malformed source, public or length line", line)); }
            let (p, n) = named_x(e);
            if ks {
                let ghost o = tp.sources@;
                tp.sources.push((p, n));
                proof { assert(pv(tp.sources@) =~= pv(o).push(named_entry(ev[k as int]))); assert(ev[k as int][0] == b"source"@); }
            } else if kp {
                let ghost o = tp.publics@;
                tp.publics.push((p, n));
                proof { assert(pv(tp.publics@) =~= pv(o).push(named_entry(ev[k as int]))); assert(ev[k as int][0] == b"public"@); }
            } else {
                let ghost o = tp.lengths@;
                tp.lengths.push((p, n));
                proof { assert(pv(tp.lengths@) =~= pv(o).push(named_entry(ev[k as int]))); assert(ev[k as int][0] == b"length"@); }
            }
        } else {
            return Err(terr(at[k].1, b"unknown kind (source, public, exclude, verdict, length or fresh)", line));
        }
        k += 1;
    }
    proof { assert(ev.subrange(0, es@.len() as int) =~= ev); }
    Ok(tp)
}

// ------------------------------------------------------------------ the root table

pub open spec fn rtv(rt: Seq<(Vec<u8>, Vec<bool>)>) -> Seq<(Seq<u8>, Seq<bool>)> { rt.map_values(|r: (Vec<u8>, Vec<bool>)| (r.0@, r.1@)) }

/// `unit_ty`.
fn x_unit_ty(m: &MirCrate, t: Ty) -> (r: bool)
    ensures r == unit_ty(*m, t),
{
    match x_rigid(m, t) {
        Some(RigidTy::Tuple(ts)) => ts.len() == 0,
        Some(RigidTy::Str) => true,
        Some(RigidTy::Ref(_, q, _)) => matches!(x_rigid(m, *q), Some(RigidTy::Str)),
        Some(RigidTy::FnDef(_, _)) | Some(RigidTy::Closure(_, _)) | Some(RigidTy::FnPtr(_)) => true,
        Some(RigidTy::Adt(_, _)) => match x_adt_row(m, t) {
            Some(a) => {
                let n = a.name.as_slice();
                bytes_eq(n, b"vstd::prelude::Ghost") || bytes_eq(n, b"vstd::prelude::Tracked")
                    || bytes_eq(n, b"vest_lib::prelude::Ghost") || bytes_eq(n, b"vest_lib::prelude::Tracked")
            },
            None => false,
        },
        _ => false,
    }
}

/// Root `insts[j]`'s parameters that may hold a secret: `ok_params`, exactly.
fn root_okp(m: &MirCrate, pol: &Policy, j: usize, b: &Body) -> (r: Option<Vec<bool>>)
    requires j < m.insts@.len(), inst_body(*m, j as nat) == Some(*b),
    ensures r matches Some(v) ==> v@ == ok_params(*m, *pol, j as nat),
{
    if b.arg_count >= b.locals.len() { return None; }
    let mut g: Vec<bool> = Vec::new();
    let mut k: usize = 0;
    while k < b.arg_count
        invariant k <= b.arg_count, b.arg_count < b.locals@.len(), g@ == ghost_params(*m, *b).subrange(0, k as int),
        decreases b.arg_count - k,
    {
        g.push(x_unit_ty(m, b.locals[k + 1].ty));
        k += 1;
        proof { assert(g@ =~= ghost_params(*m, *b).subrange(0, k as int)); }
    }
    proof { assert(g@ =~= ghost_params(*m, *b)); }
    let info = FnInfo {
        path: copy(x_fn_path(m, j)), is_root: true, attrs: attrs_of(m, m.insts[j].def), param_names: param_names(b),
        block_sites: Vec::new(), declassify_sites: Vec::new(), stmt_sites: Vec::new(), inst: j,
    };
    let a = match attrs_for(pol, &info) {
        Ok(a) => a,
        // no label and no attribute: `declared` is `None`, so only the ghost parameters
        Err(_) => return None,
    };
    let d = match decl_exec(&a, &info.param_names, &g) { Ok(d) => d, Err(_) => return None };
    proof {
        assert(declared(*m, *pol, j as nat) == Some(match d { Some(x) => Some(x@), None => None::<Seq<bool>> }));
    }
    match d {
        None => Some(g),
        Some(x) => {
            let mut v: Vec<bool> = Vec::new();
            let mut k: usize = 0;
            while k < b.arg_count
                invariant k <= b.arg_count, g@.len() == b.arg_count, x@.len() == b.arg_count, g@ == ghost_params(*m, *b),
                    v@ =~= Seq::new(k as nat, |q: int| (q < x@.len() && x@[q]) || g@[q]),
                decreases b.arg_count - k,
            {
                v.push(x[k] || g[k]);
                k += 1;
            }
            proof { assert(v@ =~= ok_params(*m, *pol, j as nat)); }
            Some(v)
        },
    }
}

/// Every root of every dump the manifests list, with its `ok_params`.
fn root_table(ms: &Vec<MirCrate>, pol: &Policy) -> (rt: Vec<(Vec<u8>, Vec<bool>)>)
    ensures forall|r: int| 0 <= r < rt@.len() ==> root_entry(ms@, *pol, #[trigger] rtv(rt@)[r]),
{
    let mut rt: Vec<(Vec<u8>, Vec<bool>)> = Vec::new();
    let mut y: usize = 0;
    while y < ms.len()
        invariant y <= ms@.len(), forall|r: int| 0 <= r < rt@.len() ==> root_entry(ms@, *pol, #[trigger] rtv(rt@)[r]),
        decreases ms.len() - y,
    {
        let m = &ms[y];
        let mut k: usize = 0;
        while k < pol.roots.len()
            invariant k <= pol.roots@.len(), y < ms@.len(), *m == ms@[y as int],
                forall|r: int| 0 <= r < rt@.len() ==> root_entry(ms@, *pol, #[trigger] rtv(rt@)[r]),
            decreases pol.roots.len() - k,
        {
            let p = &pol.roots[k];
            if let Ok(j) = root_inst(m, p.as_slice()) {
                if bytes_eq(x_fn_path(m, j).as_slice(), p.as_slice()) {
                    if let Some(b) = x_inst_body(m, j) {
                        if let Some(v) = root_okp(m, pol, j, b) {
                            let ghost o = rt@;
                            rt.push((copy(p), v));
                            proof {
                                assert(root_of(ms@[y as int], rtv(rt@)[o.len() as int].0, j as nat));
                                assert forall|r: int| 0 <= r < rt@.len() implies root_entry(ms@, *pol, #[trigger] rtv(rt@)[r]) by {
                                    if r < o.len() { assert(rtv(rt@)[r] == rtv(o)[r]); }
                                }
                            }
                        }
                    }
                }
            }
            k += 1;
        }
        y += 1;
    }
    rt
}

// ------------------------------------------------------------------ the verdict

pub open spec fn memo_ok(m: MirCrate, memo: Seq<u8>) -> bool {
    forall|u: int| 0 <= u < memo.len() && memo[u] == 1u8 ==> ty_free(m, u as Ty, tfuel(m), false)
}

/// `glob_op` (only implied).
fn x_glob_op(m: &MirCrate, fuel: usize, memo: &mut Vec<u8>, o: &Operand) -> (r: bool)
    requires fuel as nat == tfuel(*m), memo_ok(*m, old(memo)@),
    ensures memo_ok(*m, final(memo)@), final(memo)@.len() == old(memo)@.len(), glob_op(*m, *o) ==> r,
{
    match o {
        Operand::Constant(c) => {
            let np = match &c.const_.kind {
                ConstantKind::ZeroSized => true,
                ConstantKind::Allocated(a) => a.provenance.ptrs.len() == 0,
                _ => false,
            };
            !np && !free_memo(m, fuel, c.const_.ty, memo)
        },
        _ => false,
    }
}

/// `glob_rv` (only implied).
pub fn x_glob_rv(m: &MirCrate, fuel: usize, memo: &mut Vec<u8>, rv: &Rvalue) -> (r: bool)
    requires fuel as nat == tfuel(*m), memo_ok(*m, old(memo)@),
    ensures memo_ok(*m, final(memo)@), final(memo)@.len() == old(memo)@.len(), glob_rv(*m, *rv) ==> r,
{
    match rv {
        Rvalue::ThreadLocalRef(_) => true,
        Rvalue::Aggregate(_, os) => {
            let mut k: usize = 0;
            while k < os.len()
                invariant k <= os@.len(), memo_ok(*m, memo@), memo@.len() == old(memo)@.len(), fuel as nat == tfuel(*m),
                    forall|q: int| 0 <= q < k ==> !glob_op(*m, #[trigger] os@[q]),
                decreases os.len() - k,
            {
                if x_glob_op(m, fuel, memo, &os[k]) { return true; }
                k += 1;
            }
            false
        },
        Rvalue::BinaryOp(_, a, b) | Rvalue::CheckedBinaryOp(_, a, b) => {
            let x = x_glob_op(m, fuel, memo, a);
            let y = x_glob_op(m, fuel, memo, b);
            x || y
        },
        Rvalue::Cast(_, o, _) | Rvalue::Repeat(o, _) | Rvalue::UnaryOp(_, o) | Rvalue::Use(o, _) => x_glob_op(m, fuel, memo, o),
        _ => false,
    }
}

/// `allowed` (only implied); `0` when allowed, `4` when allowed only by the deep flow test (`allowed_d`), else what
/// fails: `1` unlisted (no `exclude`, and no body or one whose flows are not clean), `2` a root without a table entry,
/// `3` a root's tainted local its entry does not allow.
fn allowed_x(m: &MirCrate, pol: &Policy, tp: &TPol, rt: &Vec<(Vec<u8>, Vec<bool>)>, tabs: &Vec<FnTab>, off: &Vec<usize>,
    t: &Vec<bool>, kx: &KX, ax: &Vec<bool>, tm: &mut TyM, i: usize, dk: &XDeep, Ghost(dt): Ghost<DTabs>) -> (r: u8)
    requires tabs_ok(*m, *pol, *tp, tabs@, off@, t@.len()), i < tabs@.len(), kx_ok(t@, off@, *kx), ax@.len() == t@.len(), tym_ok(*m, *old(tm)),
        dk_ok(*dk, dt),
    ensures tym_ok(*m, *final(tm)), r == 0 ==> allowed(*m, *pol, *tp, rtv(rt@), tview(t@, off@), kview(*kx, off@), tview(ax@, off@), i as nat),
        r == 4 ==> allowed_d(*m, *pol, *tp, rtv(rt@), tview(t@, off@), kview(*kx, off@), tview(ax@, off@), dt, i as nat),
{
    let tab = &tabs[i];
    proof { assert(tab_ok(*m, *pol, *tp, i as nat, *tab)); }
    let p = x_fn_path(m, i);
    if !has_exec(&pol.roots, p.as_slice()) {
        if has_exec(&tp.excludes, p.as_slice()) { return 0; }
        proof { assert(off@.len() == tabs@.len() + 1); }
        return match x_inst_body(m, i) {
            Some(b) => if kflow_x(m, tp, t, kx, ax, off, i, b, tab.opq, tm).0 { 0 } else if x_deep_ok(m, tp, b, dk, i, tab.opq, Ghost(dt)).0 { 4 } else { 1 },
            None => if tab.hm.is_some() { 0 } else { 1 },
        };
    }
    if !tab.has_body || !bytes_eq(m.insts[i].name.as_slice(), p.as_slice()) { return 2; }
    let mut found = false;
    let mut r: usize = 0;
    while r < rt.len()
        invariant r <= rt@.len(), tabs_ok(*m, *pol, *tp, tabs@, off@, t@.len()), i < tabs@.len(), *tab == tabs@[i as int],
            tab.has_body, m.insts@[i as int].name@ == p@, p@ == fn_path(*m, i as nat), root_path(*pol, p@), tym_ok(*m, *tm),
        decreases rt.len() - r,
    {
        if bytes_eq(rt[r].0.as_slice(), p.as_slice()) {
            found = true;
            let okp = &rt[r].1;
            let mut l: usize = 0;
            let mut good = true;
            while l < tab.nloc
                invariant l <= tab.nloc, tabs_ok(*m, *pol, *tp, tabs@, off@, t@.len()), i < tabs@.len(), *tab == tabs@[i as int],
                    tab.has_body, m.insts@[i as int].name@ == p@, p@ == fn_path(*m, i as nat), root_path(*pol, p@),
                    r < rt@.len(), *okp == rt@[r as int].1, rt@[r as int].0@ == p@, tym_ok(*m, *tm),
                    good ==> forall|q: int| 0 <= q < l && #[trigger] in_t(tview(t@, off@), i as int, q) ==> 1 <= q <= okp@.len() && okp@[q - 1],
                decreases tab.nloc - l,
            {
                if get(t, off, i, l) && !(1 <= l && l <= okp.len() && okp[l - 1]) { good = false; }
                l += 1;
            }
            if good {
                proof {
                    assert(tab_ok(*m, *pol, *tp, i as nat, *tab));
                    assert(off@[i + 1] - off@[i as int] == tab.nloc);
                    assert(inst_body(*m, i as nat) is Some);
                    assert(m.insts@[i as int].name@ == p@);
                    assert(rt@[r as int].0@ == p@);
                    assert(rtv(rt@)[r as int] == (rt@[r as int].0@, okp@));
                    assert(root_path(*pol, fn_path(*m, i as nat)));
                    assert forall|q: int| #[trigger] in_t(tview(t@, off@), i as int, q) implies 1 <= q <= okp@.len() && okp@[q - 1] by {
                        lemma_in_t(t@, off@, (off@.len() - 1) as nat, i as int, q);
                    }
                }
                return 0;
            }
        }
        r += 1;
    }
    if found { 3 } else { 2 }
}

/// Whether some node of fn `i` is tainted.
pub fn any_node(t: &Vec<bool>, off: &Vec<usize>, i: usize) -> (r: bool)
    requires i + 1 < off@.len(), offs_ok(off@, (off@.len() - 1) as nat, t@.len()),
    ensures r == exists|l: int| in_t(tview(t@, off@), i as int, l),
{
    proof {
        lemma_in_t(t@, off@, (off@.len() - 1) as nat, i as int, 0);
        lemma_off_mono(off@, (off@.len() - 1) as nat, t@.len(), i as int, i + 1);
    }
    let _nf = off.len();
    let n = off[i + 1] - off[i];
    let mut l: usize = 0;
    while l < n
        invariant l <= n, i + 1 < off@.len(), offs_ok(off@, (off@.len() - 1) as nat, t@.len()), n == off@[i + 1] - off@[i as int],
            forall|q: int| 0 <= q < l ==> !in_t(tview(t@, off@), i as int, q),
        decreases n - l,
    {
        if get(t, off, i, l) { return true; }
        l += 1;
    }
    proof {
        assert forall|q: int| !in_t(tview(t@, off@), i as int, q) by { lemma_in_t(t@, off@, (off@.len() - 1) as nat, i as int, q); }
    }
    false
}

/// `call_in` (only implied).
fn call_in_x(Ghost(m): Ghost<MirCrate>, Ghost(pol): Ghost<Policy>, Ghost(tp): Ghost<TPol>, tabs: &Vec<FnTab>, off: &Vec<usize>, t: &Vec<bool>,
    i: usize, func: &Operand, args: &Vec<Operand>, tgt: Option<usize>) -> (r: bool)
    requires tabs_ok(m, pol, tp, tabs@, off@, t@.len()), i < tabs@.len(),
        on(tgt) == call_target(m, *func, args@.len()), tgt matches Some(j) ==> j < tabs@.len(),
    ensures call_in(m, tp, tview(t@, off@), i as nat, *func, args@) ==> r,
{
    let al = args_locals(args);
    let mut fl: Vec<usize> = Vec::new();
    x_op_locals(func, &mut fl);
    proof { assert(nv(fl@) =~= op_locals(*func)); }
    if any_x(t, off, i, &fl) { return true; }
    let cr = carries_x(Ghost(m), Ghost(pol), Ghost(tp), tabs, off, t, i, Ghost(*func), Ghost(args@), &al, tgt);
    let mut k: usize = 0;
    while k < cr.len()
        invariant k <= cr@.len(), cr@.len() == args@.len(), forall|q: int| 0 <= q < k ==> !cr@[q],
        decreases cr.len() - k,
    {
        if cr[k] { return true; }
        k += 1;
    }
    proof {
        if call_in(m, tp, tview(t@, off@), i as nat, *func, args@) {
            let q = choose|q: int| 0 <= q < args@.len() && #[trigger] carries(m, tp, tview(t@, off@), i as nat, *func, args@, q);
            assert(cr@[q]);
        }
    }
    false
}

/// The clause of `sites_ok` for one terminator (only implied).
fn term_ok_x(m: &MirCrate, Ghost(pol): Ghost<Policy>, Ghost(tp): Ghost<TPol>, tabs: &Vec<FnTab>, off: &Vec<usize>, t: &Vec<bool>,
    o: &Vec<bool>, i: usize, b: &Body, bb: usize, fuel: usize, memo: &mut Vec<u8>) -> (r: u8)
    requires tabs_ok(*m, pol, tp, tabs@, off@, t@.len()), i < tabs@.len(), tabs@[i as int].analysed, inst_body(*m, i as nat) == Some(*b),
        o@.len() == tabs@.len(), bb < b.blocks@.len(), fuel as nat == tfuel(*m), memo_ok(*m, old(memo)@),
    ensures memo_ok(*m, final(memo)@), final(memo)@.len() == old(memo)@.len(),
        r == 0 ==> term_site_ok(*m, pol, tp, tview(t@, off@), o@, i as nat, *b, b.blocks@[bb as int].terminator.kind),
{
    let tab = &tabs[i];
    proof { assert(tab_ok(*m, pol, tp, i as nat, *tab)); assert(tgt_ok(*m, *b, b.blocks@[bb as int].terminator.kind, tab.tg@[bb as int])); }
    match &b.blocks[bb].terminator.kind {
        TerminatorKind::Call { func, args, destination, .. } => {
            let (cal, tgt) = match &tab.tg[bb] { Tgt::Call { cal, tgt } => (*cal, *tgt), _ => { proof { assert(false); } (None, None) } };
            let tin = call_in_x(Ghost(*m), Ghost(pol), Ghost(tp), tabs, off, t, i, func, args, tgt);
            if tin && tgt.is_none() { return 3; }
            let d = destination.local;
            let org = match cal { Some(j) => o[j], None => false };
            if tin || org || (get(t, off, i, d) && !bit(&tab.fr, d)) {
                let mut k: usize = 0;
                while k < args.len()
                    invariant k <= args@.len(), memo_ok(*m, memo@), memo@.len() == old(memo)@.len(), fuel as nat == tfuel(*m),
                        forall|q: int| 0 <= q < k ==> !glob_op(*m, #[trigger] args@[q]),
                    decreases args.len() - k,
                {
                    if x_glob_op(m, fuel, memo, &args[k]) { return 4; }
                    k += 1;
                }
            }
            0
        },
        TerminatorKind::Drop { place, .. } => {
            let d = match &tab.tg[bb] { Tgt::Drop { d } => *d, _ => { proof { assert(false); } None } };
            let mut pl: Vec<usize> = Vec::new();
            x_place_locals(place, &mut pl);
            proof { assert(nv(pl@) =~= place_locals(*place)); }
            if d.is_none() && any_x(t, off, i, &pl) { 5 } else { 0 }
        },
        _ => 0,
    }
}

/// The clause of `sites_ok` for one statement (only implied): `0` when it holds, else `2` (a tainted pointer from a
/// static), `6` (a pointer made from an exposed address) or `7` (a tainted write into a buffer's length).
#[allow(unused_variables)]
fn stmt_ok_x(m: &MirCrate, Ghost(pol): Ghost<Policy>, tp: &TPol, tabs: &Vec<FnTab>, off: &Vec<usize>, t: &Vec<bool>,
    i: usize, b: &Body, s: &Statement, fuel: usize, memo: &mut Vec<u8>) -> (r: u8)
    requires tabs_ok(*m, pol, *tp, tabs@, off@, t@.len()), i < tabs@.len(), tabs@[i as int].analysed, inst_body(*m, i as nat) == Some(*b),
        fuel as nat == tfuel(*m), memo_ok(*m, old(memo)@),
    ensures memo_ok(*m, final(memo)@), final(memo)@.len() == old(memo)@.len(),
        r == 0 ==> stmt_site_ok(*m, *tp, tview(t@, off@), i as nat, *b, *s),
{
    let tab = &tabs[i];
    proof { assert(tab_ok(*m, pol, *tp, i as nat, *tab)); }
    match &s.kind {
        StatementKind::Assign(p, rv) => {
            if matches!(rv, Rvalue::Cast(CastKind::PointerWithExposedProvenance, _, _)) { return 6; }
            if !crate::taint_lw::len_write_x(m, Ghost(pol), tp, tabs, off, t, i, b, p, rv) { return 7; }
            if x_glob_rv(m, fuel, memo, rv) && !bit(&tab.fr, p.local) && get(t, off, i, p.local) { 2 } else { 0 }
        },
        _ => 0,
    }
}

/// Without `fresh` entry `e`, some analysed fn of some dump holds a tainted local that is not free and that the origins
/// mark.
fn fresh_needed(ms: &Vec<MirCrate>, pol: &Policy, tp: &TPol, tbs: &Vec<Vec<FnTab>>, offs: &Vec<Vec<usize>>, ts: &Vec<Vec<bool>>, e: usize)
    -> Result<bool, Vec<u8>>
{
    let mut fs: Vec<Vec<u8>> = Vec::new();
    let mut k: usize = 0;
    while k < tp.freshes.len()
        decreases tp.freshes.len() - k,
    {
        if k != e { fs.push(tp.freshes[k].clone()); }
        k += 1;
    }
    let tp2 = TPol { sources: Vec::new(), publics: Vec::new(), excludes: Vec::new(), verdicts: Vec::new(), lengths: Vec::new(), freshes: fs };
    let mut y: usize = 0;
    while y < ms.len() && y < tbs.len() && y < offs.len() && y < ts.len()
        decreases ms.len() - y,
    {
        let (tabs2, off2) = build_tabs(&ms[y], pol, &tp2)?;
        let g2 = crate::taint_org::org_reach(&ms[y], Ghost(*pol), Ghost(tp2), &tabs2, &off2)?;
        if crate::taint_org::glob_hit(&ms[y], &tbs[y], &offs[y], &ts[y], &off2, &g2) { return Ok(true); }
        y += 1;
    }
    Ok(false)
}

/// No tainted local of fn `i` that is not free is marked in `g` (only implied).
#[allow(unused_variables)]
fn glob_free_x(Ghost(m): Ghost<MirCrate>, Ghost(pol): Ghost<Policy>, Ghost(tp): Ghost<TPol>, tabs: &Vec<FnTab>, off: &Vec<usize>,
    t: &Vec<bool>, g: &Vec<bool>, i: usize, b: &Body) -> (r: Option<usize>)
    requires tabs_ok(m, pol, tp, tabs@, off@, t@.len()), g@.len() == t@.len(), i < tabs@.len(), inst_body(m, i as nat) == Some(*b),
    ensures r is None ==> forall|l: int| #[trigger] in_t(tview(t@, off@), i as int, l) && in_t(tview(g@, off@), i as int, l) ==> lfree(m, *b, l as nat),
{
    let tab = &tabs[i];
    proof { assert(tab_ok(m, pol, tp, i as nat, *tab)); }
    let mut l: usize = 0;
    while l < tab.nloc
        invariant l <= tab.nloc, tabs_ok(m, pol, tp, tabs@, off@, t@.len()), g@.len() == t@.len(), i < tabs@.len(), *tab == tabs@[i as int],
            inst_body(m, i as nat) == Some(*b),
            forall|q: int| 0 <= q < l && #[trigger] in_t(tview(t@, off@), i as int, q) && in_t(tview(g@, off@), i as int, q) ==> lfree(m, *b, q as nat),
        decreases tab.nloc - l,
    {
        if get(t, off, i, l) && get(g, off, i, l) && !bit(&tab.fr, l) { return Some(l); }
        proof { if (l as int) < tab.fr@.len() && tab.fr@[l as int] { assert(lfree(m, *b, l as nat)); } }
        l += 1;
    }
    proof {
        assert forall|q: int| #[trigger] in_t(tview(t@, off@), i as int, q) && in_t(tview(g@, off@), i as int, q) implies lfree(m, *b, q as nat) by {
            lemma_in_t(t@, off@, (off@.len() - 1) as nat, i as int, q);
        }
    }
    None
}

/// `sites_ok` (only implied).
#[verifier::spinoff_prover]
fn sites_x(m: &MirCrate, Ghost(pol): Ghost<Policy>, tp: &TPol, tabs: &Vec<FnTab>, off: &Vec<usize>, t: &Vec<bool>,
    o: &Vec<bool>, g: &Vec<bool>, i: usize, b: &Body, fuel: usize, memo: &mut Vec<u8>) -> (r: (u8, usize))
    requires tabs_ok(*m, pol, *tp, tabs@, off@, t@.len()), g@.len() == t@.len(), i < tabs@.len(), tabs@[i as int].analysed, inst_body(*m, i as nat) == Some(*b),
        o@.len() == tabs@.len(), fuel as nat == tfuel(*m), memo_ok(*m, old(memo)@),
    ensures memo_ok(*m, final(memo)@), final(memo)@.len() == old(memo)@.len(), r.0 == 0 ==> sites_ok(*m, pol, *tp, tview(t@, off@), o@, tview(g@, off@), i as nat, *b),
{
    if any_node(t, off, i) && x_body_bad(b) { return (1, 0); }
    let mut bb: usize = 0;
    while bb < b.blocks.len()
        invariant bb <= b.blocks@.len(), tabs_ok(*m, pol, *tp, tabs@, off@, t@.len()), i < tabs@.len(), tabs@[i as int].analysed,
            inst_body(*m, i as nat) == Some(*b), o@.len() == tabs@.len(), fuel as nat == tfuel(*m), memo_ok(*m, memo@), memo@.len() == old(memo)@.len(),
            forall|x: int| 0 <= x < bb ==> term_site_ok(*m, pol, *tp, tview(t@, off@), o@, i as nat, *b, #[trigger] b.blocks@[x].terminator.kind),
            forall|x: int, k: int| 0 <= x < bb && 0 <= k < b.blocks@[x].statements@.len()
                ==> stmt_site_ok(*m, *tp, tview(t@, off@), i as nat, *b, #[trigger] b.blocks@[x].statements@[k]),
        decreases b.blocks.len() - bb,
    {
        let ss = &b.blocks[bb].statements;
        let mut k: usize = 0;
        while k < ss.len()
            invariant k <= ss@.len(), bb < b.blocks@.len(), *ss == b.blocks@[bb as int].statements,
                tabs_ok(*m, pol, *tp, tabs@, off@, t@.len()), i < tabs@.len(), tabs@[i as int].analysed,
                inst_body(*m, i as nat) == Some(*b), fuel as nat == tfuel(*m), memo_ok(*m, memo@), memo@.len() == old(memo)@.len(),
                forall|q: int| 0 <= q < k ==> stmt_site_ok(*m, *tp, tview(t@, off@), i as nat, *b, #[trigger] ss@[q]),
            decreases ss.len() - k,
        {
            let c = stmt_ok_x(m, Ghost(pol), tp, tabs, off, t, i, b, &ss[k], fuel, memo);
            if c != 0 { return (c, bb); }
            k += 1;
        }
        let c = term_ok_x(m, Ghost(pol), Ghost(*tp), tabs, off, t, o, i, b, bb, fuel, memo);
        if c != 0 { return (c, bb); }
        bb += 1;
    }
    match glob_free_x(Ghost(*m), Ghost(pol), Ghost(*tp), tabs, off, t, g, i, b) { Some(l) => (8, l), None => (0, 0) }
}

/// Whether reached fn `i` (not a root) has a body whose flows are clean; when it has a body that is not, and no `exclude`
/// names it, an `unclean bb<n>` line names the first block that breaks `kflow_ok` (hygiene beyond the claim: an `exclude`
/// entry every reached instance of which is clean is needless, and fails in `taint_pipeline`).
fn flow_hyg(m: &MirCrate, Ghost(pol): Ghost<Policy>, tp: &TPol, tabs: &Vec<FnTab>, off: &Vec<usize>, t: &Vec<bool>, kx: &KX, ax: &Vec<bool>,
    tm: &mut TyM, i: usize, hbad: &Vec<bool>, out: &mut Vec<u8>, dk: &XDeep, Ghost(dt): Ghost<DTabs>) -> bool
    requires tabs_ok(*m, pol, *tp, tabs@, off@, t@.len()), i < tabs@.len(), kx_ok(t@, off@, *kx), ax@.len() == t@.len(), tym_ok(*m, *old(tm)),
        dk_ok(*dk, dt),
    ensures tym_ok(*m, *final(tm)),
{
    let tab = &tabs[i];
    proof { assert(tab_ok(*m, pol, *tp, i as nat, *tab)); assert(off@.len() == tabs@.len() + 1); }
    // a modeled fn with no body is clean when every call of it keeps to the model's terms (`taint_heap::hterms`)
    let b = match x_inst_body(m, i) { Some(b) => b, None => return tab.hm.is_some() && i < hbad.len() && !hbad[i] };
    let p = x_fn_path(m, i);
    let (kclean, bb) = kflow_x(m, tp, t, kx, ax, off, i, b, tab.opq, tm);
    // the deep test cleans what the shallow one does not: an `exclude` of such a fn is needless
    let (dclean, dbb) = if kclean { (true, 0) } else { x_deep_ok(m, tp, b, dk, i, tab.opq, Ghost(dt)) };
    let clean = kclean || dclean;
    if !clean {
        // an excluded fn's line names the first block each test fails at (hygiene: what keeps the exclude)
        let ex = has_exec(&tp.excludes, p.as_slice());
        put(out, if ex { b"excluded-unclean bb" as &[u8] } else { b"unclean bb" as &[u8] });
        put(out, crate::text::dec(bb as u64).as_slice());
        if ex { put(out, b" deep bb"); put(out, crate::text::dec(dbb as u64).as_slice()); }
        line(out, b"", &m.crate_name, p);
    }
    clean
}

/// Appends `<what> <crate> <path>` and a newline.
fn line(out: &mut Vec<u8>, what: &[u8], krate: &Vec<u8>, path: &Vec<u8>) {
    put(out, what);
    put(out, b" ");
    put_clean(out, krate.as_slice());
    put(out, b" ");
    put_clean(out, path.as_slice());
    put(out, b"\n");
}

/// **The verdict over one dump** (only implied): failures go to `out`; `seen` marks the exclusions reached.
#[verifier::spinoff_prover]
fn verdict_x(m: &MirCrate, pol: &Policy, tp: &TPol, rt: &Vec<(Vec<u8>, Vec<bool>)>, tabs: &Vec<FnTab>, off: &Vec<usize>,
    t: &Vec<bool>, o: &Vec<bool>, h: &Vec<bool>, g: &Vec<bool>, kx: &KX, ax: &Vec<bool>, seen: &mut Vec<bool>, need: &mut Vec<bool>,
    nreach: &mut usize, out: &mut Vec<u8>, dk: &XDeep, Ghost(dt): Ghost<DTabs>, used: &mut bool) -> (ok: bool)
    requires tabs_ok(*m, *pol, *tp, tabs@, off@, t@.len()), o@.len() == tabs@.len(), h@.len() == tabs@.len(), g@.len() == t@.len(),
        old(seen)@.len() == tp.excludes@.len(), old(need)@.len() == tp.excludes@.len(), kx_ok(t@, off@, *kx), ax@.len() == t@.len(),
        dk_ok(*dk, dt),
    ensures final(seen)@.len() == old(seen)@.len(), final(need)@.len() == old(need)@.len(), *old(used) ==> *final(used),
        ok ==> verdict_d(*m, *pol, *tp, rtv(rt@), tview(t@, off@), o@, h@, tview(g@, off@), kview(*kx, off@), tview(ax@, off@), dt),
        ok && !*final(used) ==> verdict(*m, *pol, *tp, rtv(rt@), tview(t@, off@), o@, h@, tview(g@, off@), kview(*kx, off@), tview(ax@, off@)),
{
    let ghost used0 = *used;
    let fuel = match x_tfuel(m) { Some(f) => f, None => { put(out, b"fail too many types\n"); return false; } };
    let mut memo: Vec<u8> = Vec::new();
    let mut tm = tym_new(m);
    // the modeled fns some call breaks the model's terms with (hygiene: their `exclude` is not needless)
    let mut hbad: Vec<bool> = Vec::new();
    let mut i: usize = 0;
    while i < tabs.len()
        invariant i <= tabs@.len(), hbad@.len() == i,
        decreases tabs.len() - i,
    {
        hbad.push(false);
        i += 1;
    }
    let mut i: usize = 0;
    while i < tabs.len()
        invariant i <= tabs@.len(), tabs_ok(*m, *pol, *tp, tabs@, off@, t@.len()), kx_ok(t@, off@, *kx), tym_ok(*m, tm), hbad@.len() == tabs@.len(),
        decreases tabs.len() - i,
    {
        proof { assert(tab_ok(*m, *pol, *tp, i as nat, tabs@[i as int])); }
        if tabs[i].analysed {
            if let Some(b) = x_inst_body(m, i) { let _ = crate::taint_heap::hsites_x(m, Ghost(*pol), tp, tabs, off, t, kx, i, b, &mut tm, &mut hbad); }
        }
        i += 1;
    }
    let mut ok = true;
    let mut i: usize = 0;
    while i < tabs.len()
        invariant i <= tabs@.len(), tabs_ok(*m, *pol, *tp, tabs@, off@, t@.len()), o@.len() == tabs@.len(), h@.len() == tabs@.len(), g@.len() == t@.len(),
            seen@.len() == tp.excludes@.len(), need@.len() == tp.excludes@.len(), fuel as nat == tfuel(*m), memo_ok(*m, memo@),
            kx_ok(t@, off@, *kx), ax@.len() == t@.len(), tym_ok(*m, tm), hbad@.len() == tabs@.len(), dk_ok(*dk, dt), used0 ==> *used,
            ok ==> forall|ii: nat| ii < i && #[trigger] reached(tview(t@, off@), h@, ii) ==> allowed_d(*m, *pol, *tp, rtv(rt@), tview(t@, off@), kview(*kx, off@), tview(ax@, off@), dt, ii),
            ok && !*used ==> forall|ii: nat| ii < i && #[trigger] reached(tview(t@, off@), h@, ii) ==> allowed(*m, *pol, *tp, rtv(rt@), tview(t@, off@), kview(*kx, off@), tview(ax@, off@), ii),
            ok ==> forall|ii: nat| ii < i && #[trigger] analysed(*m, *pol, ii) ==> sites_ok(*m, *pol, *tp, tview(t@, off@), o@, tview(g@, off@), ii, inst_body(*m, ii)->Some_0)
                && crate::taint_heap::hsites_ok(*m, *tp, tview(t@, off@), kview(*kx, off@), ii, inst_body(*m, ii)->Some_0),
        decreases tabs.len() - i,
    {
        let tab = &tabs[i];
        proof { assert(tab_ok(*m, *pol, *tp, i as nat, *tab)); }
        if h[i] || any_node(t, off, i) {
            *nreach = if *nreach < usize::MAX { *nreach + 1 } else { *nreach };
            let p = x_fn_path(m, i);
            put(out, b"reach locals");
            let mut l: usize = 0;
            while l < tab.nloc
                invariant tabs_ok(*m, *pol, *tp, tabs@, off@, t@.len()), i < tabs@.len(), *tab == tabs@[i as int],
                decreases tab.nloc - l,
            {
                if get(t, off, i, l) { put(out, b" "); put(out, crate::text::dec(l as u64).as_slice()); }
                l += 1;
            }
            line(out, b"", &m.crate_name, p);
            match allowed_x(m, pol, tp, rt, tabs, off, t, kx, ax, &mut tm, i, dk, Ghost(dt)) {
                0 => {},
                4 => { *used = true; },
                1 => { line(out, b"fail unlisted", &m.crate_name, p); ok = false; },
                2 => { line(out, b"fail root-no-entry", &m.crate_name, p); ok = false; },
                _ => {
                    put(out, b"fail root-param locals");
                    let mut l: usize = 0;
                    while l < tab.nloc
                        invariant tabs_ok(*m, *pol, *tp, tabs@, off@, t@.len()), i < tabs@.len(), *tab == tabs@[i as int],
                        decreases tab.nloc - l,
                    {
                        if get(t, off, i, l) { put(out, b" "); put(out, crate::text::dec(l as u64).as_slice()); }
                        l += 1;
                    }
                    line(out, b"", &m.crate_name, p);
                    ok = false;
                },
            }
            // an exclusion is used only by a reached fn that is no root (one naming a root stays stale, and fails)
            let nroot = !has_exec(&pol.roots, p.as_slice());
            let clean = nroot && flow_hyg(m, Ghost(*pol), tp, tabs, off, t, kx, ax, &mut tm, i, &hbad, out, dk, Ghost(dt));
            let mut e: usize = 0;
            while e < tp.excludes.len()
                invariant e <= tp.excludes@.len(), seen@.len() == tp.excludes@.len(), need@.len() == tp.excludes@.len(),
                decreases tp.excludes.len() - e,
            {
                if nroot && bytes_eq(tp.excludes[e].as_slice(), p.as_slice()) {
                    seen.set(e, true);
                    if !clean { need.set(e, true); }
                }
                e += 1;
            }
        }
        if tab.analysed {
            let b = match x_inst_body(m, i) { Some(b) => b, None => { proof { assert(false); } return false; } };
            let (c, bb) = sites_x(m, Ghost(*pol), tp, tabs, off, t, o, g, i, b, fuel, &mut memo);
            if c != 0 {
                if c == 1 { put(out, b"fail site-opaque-body"); } else if c == 2 { put(out, b"fail site-static-read"); }
                else if c == 3 { put(out, b"fail site-unresolved-call"); } else if c == 4 { put(out, b"fail site-static-arg"); }
                else if c == 6 { put(out, b"fail site-exposed-pointer"); }
                else if c == 7 { put(out, b"fail site-length-write"); } else if c == 8 { put(out, b"fail site-global-pointer"); }  else { put(out, b"fail site-unresolved-drop"); }
                put(out, if c == 8 { b" _" as &[u8] } else { b" bb" as &[u8] });
                put(out, crate::text::dec(bb as u64).as_slice());
                line(out, b"", &m.crate_name, x_fn_path(m, i));
                ok = false;
            }
            if let Some(hb) = crate::taint_heap::hsites_x(m, Ghost(*pol), tp, tabs, off, t, kx, i, b, &mut tm, &mut hbad) {
                put(out, b"fail site-heap-call bb");
                put(out, crate::text::dec(hb as u64).as_slice());
                line(out, b"", &m.crate_name, x_fn_path(m, i));
                ok = false;
            }
        }
        proof {
            if ok {
                assert(reached(tview(t@, off@), h@, i as nat) == (h@[i as int] || exists|l: int| in_t(tview(t@, off@), i as int, l)));
            }
        }
        i += 1;
    }
    ok
}

// ------------------------------------------------------------------ the tables

/// Every fn's table and the node offsets.
fn build_tabs(m: &MirCrate, pol: &Policy, tp: &TPol) -> (r: Result<(Vec<FnTab>, Vec<usize>), Vec<u8>>)
    ensures r matches Ok((tabs, off)) ==> off@.len() >= 1 && tabs_ok(*m, *pol, *tp, tabs@, off@, off@.last() as nat),
{
    let fuel = match x_tfuel(m) { Some(f) => f, None => return Err(cat(b"taint: too many types", b"")) };
    let mut memo: Vec<u8> = Vec::new();
    let mut k: usize = 0;
    while k < m.tys.len()
        invariant k <= m.tys@.len(), memo@.len() == k, forall|u: int| 0 <= u < memo@.len() ==> memo@[u] == 0u8,
        decreases m.tys.len() - k,
    {
        memo.push(0u8);
        k += 1;
    }
    let mut tabs: Vec<FnTab> = Vec::new();
    let mut off: Vec<usize> = Vec::new();
    off.push(0);
    let mut i: usize = 0;
    while i < m.insts.len()
        invariant i <= m.insts@.len(), tabs@.len() == i, off@.len() == i + 1, off@[0] == 0, fuel as nat == tfuel(*m),
            forall|u: int| 0 <= u < memo@.len() && memo@[u] == 1u8 ==> ty_free(*m, u as Ty, tfuel(*m), false),
            forall|a: int, c: int| 0 <= a <= c <= i ==> off@[a] <= off@[c],
            forall|q: int| 0 <= q < i ==> tab_ok(*m, *pol, *tp, q as nat, #[trigger] tabs@[q]) && off@[q + 1] - off@[q] == tabs@[q].nloc,
        decreases m.insts.len() - i,
    {
        let x = match fn_tab(m, pol, tp, i, fuel, &mut memo) {
            Some(x) => x,
            None => { let mut e = cat(b"taint: malformed fn ", b""); put_clean(&mut e, x_fn_path(m, i).as_slice()); return Err(e); },
        };
        let last = off[i];
        if x.nloc > usize::MAX - last { return Err(cat(b"taint: too many locals", b"")); }
        off.push(last + x.nloc);
        tabs.push(x);
        i += 1;
    }
    Ok((tabs, off))
}

// ------------------------------------------------------------------ the pipeline

/// Whether some dump holds fn `v` as a `verdict` root (its table's `vr`): hygiene beyond the claim.
fn verdict_found(ms: &Vec<MirCrate>, tbs: &Vec<Vec<FnTab>>, v: &Vec<u8>) -> bool {
    let mut y: usize = 0;
    while y < ms.len() && y < tbs.len()
        decreases ms.len() - y,
    {
        let (m, tb) = (&ms[y], &tbs[y]);
        let mut i: usize = 0;
        while i < tb.len() && i < m.insts.len()
            decreases tb.len() - i,
        {
            if (tb[i].vr || tb[i].va) && bytes_eq(x_fn_path(m, i).as_slice(), v.as_slice()) { return true; }
            i += 1;
        }
        y += 1;
    }
    false
}

/// Whether source entry `e` names a node of some dump.
fn src_found_x(ms: &Vec<MirCrate>, e: &(Vec<u8>, Vec<u8>)) -> (r: bool)
    ensures r ==> src_found(ms@, (e.0@, e.1@)),
{
    let mut one: Vec<(Vec<u8>, Vec<u8>)> = Vec::new();
    one.push((copy(&e.0), copy(&e.1)));
    proof { assert(pv(one@)[0] == (e.0@, e.1@)); }
    let mut y: usize = 0;
    while y < ms.len()
        invariant y <= ms@.len(), one@.len() == 1, pv(one@)[0] == (e.0@, e.1@),
        decreases ms.len() - y,
    {
        let m = &ms[y];
        let mut i: usize = 0;
        while i < m.insts.len()
            invariant i <= m.insts@.len(), y < ms@.len(), *m == ms@[y as int], one@.len() == 1, pv(one@)[0] == (e.0@, e.1@),
            decreases m.insts.len() - i,
        {
            if let Some(b) = x_inst_body(m, i) {
                if let Some(v) = entry_nodes(m, i, b, &one) {
                    let mut l: usize = 0;
                    while l < v.len()
                        invariant l <= v@.len(), y < ms@.len(), *m == ms@[y as int], one@.len() == 1, pv(one@)[0] == (e.0@, e.1@), i < m.insts@.len(),
                            forall|ll: int| 0 <= ll < v@.len() ==> (#[trigger] v@[ll] <==> named_by(*m, pv(one@), one@.len() as int, i as nat, ll as nat)),
                        decreases v.len() - l,
                    {
                        if v[l] {
                            proof {
                                let ll = l as nat;
                                assert(v@[l as int]);
                                assert(named_by(*m, pv(one@), one@.len() as int, i as nat, ll));
                                let k = choose|k: int| 0 <= k < one@.len() && #[trigger] entry_node(*m, pv(one@)[k], i as nat, ll);
                                assert(entry_node(ms@[y as int], (e.0@, e.1@), i as nat, ll));
                            }
                            return true;
                        }
                        l += 1;
                    }
                }
            }
            i += 1;
        }
        y += 1;
    }
    false
}

/// **The secret-reach check.** `Ok((report, ok, deep))`; `Err` when an input does not parse or a reach does not settle.
/// `deep`: some reached fn is allowed only by the deep flow test; without it the shallow claim `taint_sound` holds too.
pub fn taint_pipeline(dumps: &Vec<Vec<u8>>, tfile: &[u8], manifests: &Vec<Vec<u8>>) -> (r: Result<(Vec<u8>, bool, bool), Vec<u8>>)
    ensures r matches Ok((_, ok, deep)) ==> taint_sound_d(views(dumps@), tfile@, views(manifests@), ok)
        && taint_sound(views(dumps@), tfile@, views(manifests@), ok && !deep),
{
    let pol = parse_manifests(manifests)?;
    let tp = parse_taint(tfile)?;
    let mut ms: Vec<MirCrate> = Vec::new();
    let mut y: usize = 0;
    while y < dumps.len()
        invariant y <= dumps@.len(), dumps_are(views(dumps@).subrange(0, y as int), ms@),
        decreases dumps.len() - y,
    {
        let j = match parse(dumps[y].as_slice()) { Some(j) => j, None => return Err(cat(b"taint: a dump is not JSON in the dump's subset", b"")) };
        let m = match decode(j) { Some(m) => m, None => return Err(cat(b"taint: a dump does not decode as a MIR crate", b"")) };
        let ghost o = ms@;
        ms.push(m);
        proof {
            let v = views(dumps@).subrange(0, y + 1);
            assert(v.len() == ms@.len());
            assert forall|x: int| 0 <= x < ms@.len() implies exists|j: Json| print(j) == #[trigger] v[x]
                && (forall|j2: Json| #[trigger] print(j2) == v[x] ==> jeq(j2, j)) && decode_crate(j, ms@[x]) by {
                if x < o.len() {
                    assert(v[x] == views(dumps@).subrange(0, y as int)[x]);
                    assert(ms@[x] == o[x]);
                } else {
                    assert(v[x] == dumps@[y as int]@);
                    assert forall|j2: Json| #[trigger] print(j2) == v[x] implies jeq(j2, j) by {
                        crate::json_inj::theorem_print_injective(j2, j);
                    }
                }
            }
        }
        y += 1;
    }
    proof { assert(views(dumps@).subrange(0, dumps@.len() as int) =~= views(dumps@)); }
    let rt = root_table(&ms, &pol);
    let mut ts: Vec<Vec<bool>> = Vec::new();
    let mut os: Vec<Vec<bool>> = Vec::new();
    let mut hs: Vec<Vec<bool>> = Vec::new();
    let mut offs: Vec<Vec<usize>> = Vec::new();
    let mut tbs: Vec<Vec<FnTab>> = Vec::new();
    let mut gs: Vec<Vec<bool>> = Vec::new();
    let mut ks: Vec<KX> = Vec::new();
    let mut acs: Vec<Vec<bool>> = Vec::new();
    let mut y: usize = 0;
    while y < ms.len()
        invariant y <= ms@.len(), ts@.len() == y, os@.len() == y, hs@.len() == y, offs@.len() == y, tbs@.len() == y, gs@.len() == y, ks@.len() == y,
            acs@.len() == y,
            forall|x: int| 0 <= x < y ==> tabs_ok(ms@[x], pol, tp, #[trigger] tbs@[x]@, offs@[x]@, ts@[x]@.len())
                && os@[x]@.len() == tbs@[x]@.len() && hs@[x]@.len() == tbs@[x]@.len() && gs@[x]@.len() == ts@[x]@.len()
                && t_closed(ms@[x], pol, tp, tview(ts@[x]@, offs@[x]@), os@[x]@, hs@[x]@)
                && crate::taint_org::g_closed(ms@[x], tp, tview(gs@[x]@, offs@[x]@))
                && kx_ok(ts@[x]@, offs@[x]@, ks@[x]) && k_closed(ms@[x], pol, tp, tview(ts@[x]@, offs@[x]@), os@[x]@, kview(ks@[x], offs@[x]@))
                && acs@[x]@.len() == ts@[x]@.len()
                && a_closed(ms@[x], pol, tp, tview(ts@[x]@, offs@[x]@), os@[x]@, kview(ks@[x], offs@[x]@), tview(acs@[x]@, offs@[x]@)),
        decreases ms.len() - y,
    {
        let (tabs, off) = build_tabs(&ms[y], &pol, &tp)?;
        let (t, o, h) = taint_reach(&ms[y], Ghost(pol), Ghost(tp), &tabs, &off)?;
        let g = crate::taint_org::org_reach(&ms[y], Ghost(pol), Ghost(tp), &tabs, &off)?;
        let kx = kind_reach(&ms[y], Ghost(pol), &tp, &tabs, &off, &t, &o)?;
        let ax = crate::taint_ax::acc_reach(&ms[y], Ghost(pol), &tp, &tabs, &off, &t, &o, &kx)?;
        ts.push(t); os.push(o); hs.push(h); offs.push(off); tbs.push(tabs); gs.push(g); ks.push(kx); acs.push(ax);
        y += 1;
    }
    let mut out: Vec<u8> = Vec::new();
    let mut ok = true;
    let mut seen: Vec<bool> = Vec::new();
    let mut need: Vec<bool> = Vec::new();
    let mut e: usize = 0;
    while e < tp.excludes.len()
        invariant e <= tp.excludes@.len(), seen@.len() == e, need@.len() == e,
        decreases tp.excludes.len() - e,
    {
        seen.push(false);
        need.push(false);
        e += 1;
    }
    proof {
        assert forall|x: int| 0 <= x < ms@.len() implies #[trigger] crate::taint_dw::tabs_all(ms@[x], pol, tp, tbs@[x]@) by {
            crate::taint_dflow::lemma_tabs_all(ms@[x], pol, tp, tbs@[x]@, offs@[x]@, ts@[x]@.len());
        }
    }
    let (dks, gd) = x_deep_all(&ms, &pol, &tp, &tbs, &os, &ts, &hs, &mut out);
    let ghost dts = gd@;
    let mut dused = false;
    let mut nreach: usize = 0;
    let mut y: usize = 0;
    while y < ms.len()
        invariant y <= ms@.len(), ts@.len() == ms@.len(), os@.len() == ms@.len(), hs@.len() == ms@.len(), offs@.len() == ms@.len(),
            tbs@.len() == ms@.len(), seen@.len() == tp.excludes@.len(), need@.len() == tp.excludes@.len(), gs@.len() == ms@.len(), ks@.len() == ms@.len(),
            acs@.len() == ms@.len(),
            forall|x: int| 0 <= x < ms@.len() ==> tabs_ok(ms@[x], pol, tp, #[trigger] tbs@[x]@, offs@[x]@, ts@[x]@.len())
                && os@[x]@.len() == tbs@[x]@.len() && hs@[x]@.len() == tbs@[x]@.len() && gs@[x]@.len() == ts@[x]@.len()
                && t_closed(ms@[x], pol, tp, tview(ts@[x]@, offs@[x]@), os@[x]@, hs@[x]@)
                && crate::taint_org::g_closed(ms@[x], tp, tview(gs@[x]@, offs@[x]@))
                && kx_ok(ts@[x]@, offs@[x]@, ks@[x]) && k_closed(ms@[x], pol, tp, tview(ts@[x]@, offs@[x]@), os@[x]@, kview(ks@[x], offs@[x]@))
                && acs@[x]@.len() == ts@[x]@.len()
                && a_closed(ms@[x], pol, tp, tview(ts@[x]@, offs@[x]@), os@[x]@, kview(ks@[x], offs@[x]@), tview(acs@[x]@, offs@[x]@)),
            deeps_ok(ms@, pol, tp, os@, dks@, dts),
            ok ==> forall|x: int| 0 <= x < y ==> #[trigger] verdict_d(ms@[x], pol, tp, rtv(rt@), tview(ts@[x]@, offs@[x]@), os@[x]@, hs@[x]@,
                tview(gs@[x]@, offs@[x]@), kview(ks@[x], offs@[x]@), tview(acs@[x]@, offs@[x]@), dts[x]),
            ok && !dused ==> forall|x: int| 0 <= x < y ==> #[trigger] verdict(ms@[x], pol, tp, rtv(rt@), tview(ts@[x]@, offs@[x]@), os@[x]@, hs@[x]@,
                tview(gs@[x]@, offs@[x]@), kview(ks@[x], offs@[x]@), tview(acs@[x]@, offs@[x]@)),
        decreases ms.len() - y,
    {
        proof {
            assert(tabs_ok(ms@[y as int], pol, tp, tbs@[y as int]@, offs@[y as int]@, ts@[y as int]@.len()));
            lemma_deeps(ms@, pol, tp, os@, dks@, dts, y as int);
        }
                if !verdict_x(&ms[y], &pol, &tp, &rt, &tbs[y], &offs[y], &ts[y], &os[y], &hs[y], &gs[y], &ks[y], &acs[y], &mut seen, &mut need, &mut nreach, &mut out,
            &dks[y], Ghost(dts[y as int]), &mut dused) {
            ok = false;
        }
        y += 1;
    }
    let mut k: usize = 0;
    while k < tp.sources.len()
        invariant k <= tp.sources@.len(), ok ==> forall|q: int| 0 <= q < k ==> #[trigger] src_found(ms@, pv(tp.sources@)[q]),
            ok ==> forall|x: int| 0 <= x < ms@.len() ==> #[trigger] verdict_d(ms@[x], pol, tp, rtv(rt@), tview(ts@[x]@, offs@[x]@), os@[x]@, hs@[x]@,
                tview(gs@[x]@, offs@[x]@), kview(ks@[x], offs@[x]@), tview(acs@[x]@, offs@[x]@), dts[x]),
            ok && !dused ==> forall|x: int| 0 <= x < ms@.len() ==> #[trigger] verdict(ms@[x], pol, tp, rtv(rt@), tview(ts@[x]@, offs@[x]@), os@[x]@, hs@[x]@,
                tview(gs@[x]@, offs@[x]@), kview(ks@[x], offs@[x]@), tview(acs@[x]@, offs@[x]@)),
        decreases tp.sources.len() - k,
    {
        if !src_found_x(&ms, &tp.sources[k]) { put(&mut out, b"fail source-not-found "); put_clean(&mut out, tp.sources[k].0.as_slice()); put(&mut out, b"\n"); ok = false; }
        k += 1;
    }
    // hygiene beyond the claim: a public entry that names no node, and an exclusion no dump reaches, are stale, and fail
    let ghost ok_core = ok;
    let mut k: usize = 0;
    while k < tp.publics.len()
        invariant ok ==> ok_core,
        decreases tp.publics.len() - k,
    {
        if !src_found_x(&ms, &tp.publics[k]) { put(&mut out, b"fail stale-public "); put_clean(&mut out, tp.publics[k].0.as_slice()); put(&mut out, b"\n"); ok = false; }
        k += 1;
    }
    // (exclusions)
    let mut e: usize = 0;
    while e < tp.excludes.len()
        invariant e <= tp.excludes@.len(), seen@.len() == tp.excludes@.len(), need@.len() == tp.excludes@.len(), ok ==> ok_core,
        decreases tp.excludes.len() - e,
    {
        if !seen[e] { put(&mut out, b"fail stale-exclude "); put_clean(&mut out, tp.excludes[e].as_slice()); put(&mut out, b"\n"); ok = false; }
        else if !need[e] { put(&mut out, b"fail needless-exclude "); put_clean(&mut out, tp.excludes[e].as_slice()); put(&mut out, b"\n"); ok = false; }
        e += 1;
    }
    // (verdicts: each names a root that some dump holds with a body returning a verdict type)
    let mut e: usize = 0;
    while e < tp.verdicts.len()
        invariant ok ==> ok_core,
        decreases tp.verdicts.len() - e,
    {
        if !verdict_found(&ms, &tbs, &tp.verdicts[e]) {
            put(&mut out, b"fail stale-verdict "); put_clean(&mut out, tp.verdicts[e].as_slice()); put(&mut out, b"\n"); ok = false;
        }
        e += 1;
    }
    // (lengths: each names a struct field of a length's type in some dump, and some reached read relies on it)
    let mut found: Vec<bool> = Vec::new();
    let mut used: Vec<bool> = Vec::new();
    let mut e: usize = 0;
    while e < tp.lengths.len()
        invariant e <= tp.lengths@.len(), found@.len() == e, used@.len() == e,
        decreases tp.lengths.len() - e,
    {
        found.push(false);
        used.push(false);
        e += 1;
    }
    let mut y: usize = 0;
    while y < ms.len() && y < tbs.len() && y < offs.len() && y < ts.len()
        invariant found@.len() == tp.lengths@.len(), used@.len() == tp.lengths@.len(),
        decreases ms.len() - y,
    {
        crate::taint_len::lengths_found(&ms[y], &tp, &mut found);
        crate::taint_len::lengths_used(&ms[y], &tp, &tbs[y], &offs[y], &ts[y], &mut used);
        y += 1;
    }
    let mut e: usize = 0;
    while e < tp.lengths.len()
        invariant e <= tp.lengths@.len(), found@.len() == tp.lengths@.len(), used@.len() == tp.lengths@.len(), ok ==> ok_core,
        decreases tp.lengths.len() - e,
    {
        let what: &[u8] = if !found[e] { b"fail stale-length " } else if !used[e] { b"fail needless-length " } else { b"" };
        if what.len() > 0 {
            put(&mut out, what); put_clean(&mut out, tp.lengths[e].0.as_slice()); put(&mut out, b" ");
            put_clean(&mut out, tp.lengths[e].1.as_slice()); put(&mut out, b"\n"); ok = false;
        }
        e += 1;
    }
    // (fresh: each names a fn with no body in some dump, and without it some analysed fn fails site-global-pointer)
    let mut found: Vec<bool> = Vec::new();
    let mut e: usize = 0;
    while e < tp.freshes.len()
        invariant e <= tp.freshes@.len(), found@.len() == e,
        decreases tp.freshes.len() - e,
    {
        found.push(false);
        e += 1;
    }
    let mut y: usize = 0;
    while y < ms.len() && y < tbs.len()
        invariant found@.len() == tp.freshes@.len(),
        decreases ms.len() - y,
    {
        crate::taint_org::freshes_found(&ms[y], &tp, &tbs[y], &mut found);
        y += 1;
    }
    let mut e: usize = 0;
    while e < tp.freshes.len()
        invariant e <= tp.freshes@.len(), found@.len() == tp.freshes@.len(), ok ==> ok_core,
        decreases tp.freshes.len() - e,
    {
        let what: &[u8] = if !found[e] { b"fail stale-fresh " } else if !fresh_needed(&ms, &pol, &tp, &tbs, &offs, &ts, e)? { b"fail needless-fresh " } else { b"" };
        if what.len() > 0 { put(&mut out, what); put_clean(&mut out, tp.freshes[e].as_slice()); put(&mut out, b"\n"); ok = false; }
        e += 1;
    }
    put(&mut out, b"taint: ");
    put(&mut out, crate::text::dec(nreach as u64).as_slice());
    put(&mut out, b" fns reached, ");
    put(&mut out, crate::text::dec(rt.len() as u64).as_slice());
    put(&mut out, b" root entries\n");
    proof {
        let tsv = Seq::new(ms@.len(), |x: int| tview(ts@[x]@, offs@[x]@));
        let osv = Seq::new(ms@.len(), |x: int| os@[x]@);
        let hsv = Seq::new(ms@.len(), |x: int| hs@[x]@);
        let gsv = Seq::new(ms@.len(), |x: int| tview(gs@[x]@, offs@[x]@));
        let ksv = Seq::new(ms@.len(), |x: int| kview(ks@[x], offs@[x]@));
        let asv = Seq::new(ms@.len(), |x: int| tview(acs@[x]@, offs@[x]@));
        assert forall|y: int| 0 <= y < ms@.len() implies #[trigger] t_closed(ms@[y], pol, tp, tsv[y], osv[y], hsv[y]) by {
            assert(tsv[y] == tview(ts@[y]@, offs@[y]@) && osv[y] == os@[y]@ && hsv[y] == hs@[y]@);
            assert(tabs_ok(ms@[y], pol, tp, tbs@[y]@, offs@[y]@, ts@[y]@.len()));
        }
        assert forall|y: int| 0 <= y < ms@.len() implies #[trigger] crate::taint_org::g_closed(ms@[y], tp, gsv[y]) by {
            assert(tabs_ok(ms@[y], pol, tp, tbs@[y]@, offs@[y]@, ts@[y]@.len()));
        }
        assert forall|y: int| 0 <= y < ms@.len() implies #[trigger] k_closed(ms@[y], pol, tp, tsv[y], osv[y], ksv[y]) by {
            assert(tabs_ok(ms@[y], pol, tp, tbs@[y]@, offs@[y]@, ts@[y]@.len()));
            assert(tsv[y] == tview(ts@[y]@, offs@[y]@) && osv[y] == os@[y]@ && ksv[y] == kview(ks@[y], offs@[y]@));
        }
        assert forall|y: int| 0 <= y < ms@.len() implies #[trigger] a_closed(ms@[y], pol, tp, tsv[y], osv[y], ksv[y], asv[y]) by {
            assert(tabs_ok(ms@[y], pol, tp, tbs@[y]@, offs@[y]@, ts@[y]@.len()));
            assert(tsv[y] == tview(ts@[y]@, offs@[y]@) && osv[y] == os@[y]@ && ksv[y] == kview(ks@[y], offs@[y]@) && asv[y] == tview(acs@[y]@, offs@[y]@));
        }
        if ok {
            assert(ok_core);
            assert forall|y: int| 0 <= y < ms@.len() implies #[trigger] verdict_d(ms@[y], pol, tp, rtv(rt@), tsv[y], osv[y], hsv[y], gsv[y], ksv[y], asv[y], dts[y]) by {
                assert(tsv[y] == tview(ts@[y]@, offs@[y]@) && osv[y] == os@[y]@ && hsv[y] == hs@[y]@ && gsv[y] == tview(gs@[y]@, offs@[y]@));
                assert(ksv[y] == kview(ks@[y], offs@[y]@) && asv[y] == tview(acs@[y]@, offs@[y]@));
            }
            if !dused {
                assert forall|y: int| 0 <= y < ms@.len() implies #[trigger] verdict(ms@[y], pol, tp, rtv(rt@), tsv[y], osv[y], hsv[y], gsv[y], ksv[y], asv[y]) by {
                    assert(tsv[y] == tview(ts@[y]@, offs@[y]@) && osv[y] == os@[y]@ && hsv[y] == hs@[y]@ && gsv[y] == tview(gs@[y]@, offs@[y]@));
                    assert(ksv[y] == kview(ks@[y], offs@[y]@) && asv[y] == tview(acs@[y]@, offs@[y]@));
                }
            }
            assert(sources_found(ms@, tp));
        }
        assert forall|y: int| 0 <= y < ms@.len() implies #[trigger] d_closed(ms@[y], pol, tp, osv[y], dts[y]) by {
            lemma_deeps(ms@, pol, tp, os@, dks@, dts, y);
            assert(osv[y] == os@[y]@);
        }
        let w = TWit { ms: ms@, pol, tp, rt: rtv(rt@), ts: tsv, os: osv, hs: hsv, gs: gsv, ks: ksv, ats: asv };
        assert(taint_wit(views(dumps@), tfile@, views(manifests@), ok && !dused, w));
        lemma_deeps_len(ms@, pol, tp, os@, dks@, dts);
        let x = TWitD { w, ds: dts };
        assert(taint_wit_d(views(dumps@), tfile@, views(manifests@), ok, x));
    }
    Ok((out, ok, dused))
}

} // verus!
