//! The secret-reach check (verified): per dump, the reach's fixpoint (passes that apply every rule
//! of `taint::closed` and report whether they changed anything: a pass that changes nothing has
//! checked every rule), then the verdict; `taint_pipeline` over all the dumps of a run, with
//! `taint::taint_sound` in its ensures.
#[cfg(verus_keep_ghost)]
use crate::json_inj::jeq;
#[allow(unused_imports)]
use crate::json::*;
use crate::look::*;
use crate::mir::*;
use crate::pipeline::cat;
#[allow(unused_imports)]
use crate::pipeline::*;
#[allow(unused_imports)]
use crate::policy::*;
#[allow(unused_imports)]
use crate::rel::*;
#[allow(unused_imports)]
use crate::schema::*;
#[allow(unused_imports)]
use crate::sem::*;
#[allow(unused_imports)]
use crate::taint::*;
#[allow(unused_imports)]
use crate::taint_x::*;
use crate::taint_len::*;
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ the flat node table

/// Node table `t` cut into per-fn rows at offsets `off`.
pub open spec fn tview(t: Seq<bool>, off: Seq<usize>) -> Seq<Seq<bool>> {
    Seq::new((off.len() - 1) as nat, |i: int| t.subrange(off[i] as int, off[i + 1] as int))
}

pub open spec fn offs_ok(off: Seq<usize>, n: nat, tl: nat) -> bool {
    &&& off.len() == n + 1 && off[0] == 0 && off[n as int] == tl
    &&& forall|a: int, c: int| 0 <= a <= c <= n ==> off[a] <= off[c]
}

pub proof fn lemma_in_t(t: Seq<bool>, off: Seq<usize>, n: nat, i: int, l: int)
    requires offs_ok(off, n, t.len()),
    ensures in_t(tview(t, off), i, l) == (0 <= i < n && 0 <= l < off[i + 1] - off[i] && t[off[i] + l]),
{
    if 0 <= i < n {
        assert(off[i] <= off[i + 1] && off[i + 1] <= off[n as int]);
        assert(tview(t, off)[i] == t.subrange(off[i] as int, off[i + 1] as int));
    }
}

pub proof fn lemma_off_mono(off: Seq<usize>, n: nat, tl: nat, a: int, c: int)
    requires offs_ok(off, n, tl), 0 <= a <= c <= n,
    ensures off[a] <= off[c],
{}

/// Every fn's tables are right, and its row has its locals' count.
pub open spec fn tabs_ok(m: MirCrate, pol: Policy, tp: TPol, tabs: Seq<FnTab>, off: Seq<usize>, tl: nat) -> bool {
    &&& tabs.len() == m.insts@.len() && offs_ok(off, tabs.len(), tl)
    &&& forall|i: int| 0 <= i < tabs.len() ==> tab_ok(m, pol, tp, i as nat, #[trigger] tabs[i]) && off[i + 1] - off[i] == tabs[i].nloc
}

/// Whether node `(i, l)` is set (`l` in its row).
pub fn get(t: &Vec<bool>, off: &Vec<usize>, i: usize, l: usize) -> (r: bool)
    requires i + 1 < off@.len(), offs_ok(off@, (off@.len() - 1) as nat, t@.len()),
    ensures r == in_t(tview(t@, off@), i as int, l as int),
{
    proof {
        lemma_in_t(t@, off@, (off@.len() - 1) as nat, i as int, l as int);
        lemma_off_mono(off@, (off@.len() - 1) as nat, t@.len(), i as int, i + 1);
        lemma_off_mono(off@, (off@.len() - 1) as nat, t@.len(), i + 1, off@.len() - 1);
    }
    let _nf = off.len();
    let (lo, hi) = (off[i], off[i + 1]);
    if l < hi - lo { t[lo + l] } else { false }
}

/// Whether any of `ls` is set in row `i`.
pub fn any_x(t: &Vec<bool>, off: &Vec<usize>, i: usize, ls: &Vec<usize>) -> (r: bool)
    requires i + 1 < off@.len(), offs_ok(off@, (off@.len() - 1) as nat, t@.len()),
    ensures r == any_t(tview(t@, off@), i as nat, nv(ls@)),
{
    let mut k: usize = 0;
    while k < ls.len()
        invariant k <= ls@.len(), i + 1 < off@.len(), offs_ok(off@, (off@.len() - 1) as nat, t@.len()),
            forall|q: int| 0 <= q < k ==> !in_t(tview(t@, off@), i as int, #[trigger] nv(ls@)[q] as int),
        decreases ls.len() - k,
    {
        if get(t, off, i, ls[k]) { proof { assert(in_t(tview(t@, off@), i as int, nv(ls@)[k as int] as int)); } return true; }
        k += 1;
    }
    false
}

/// Sets node `(i, l)` if unset (`ch` records the change); `Err` when `l` is outside fn `i`'s locals.
pub fn need(t: &mut Vec<bool>, off: &Vec<usize>, i: usize, l: usize, ch: &mut bool) -> (r: Result<(), ()>)
    requires i + 1 < off@.len(), offs_ok(off@, (off@.len() - 1) as nat, old(t)@.len()),
    ensures final(t)@.len() == old(t)@.len(), *old(ch) ==> *final(ch), !*final(ch) ==> final(t)@ == old(t)@,
        r is Ok ==> in_t(tview(final(t)@, off@), i as int, l as int),
{
    proof {
        lemma_in_t(t@, off@, (off@.len() - 1) as nat, i as int, l as int);
        lemma_off_mono(off@, (off@.len() - 1) as nat, t@.len(), i as int, i + 1);
        lemma_off_mono(off@, (off@.len() - 1) as nat, t@.len(), i + 1, off@.len() - 1);
    }
    let _nf = off.len();
    let (lo, hi) = (off[i], off[i + 1]);
    if l >= hi - lo { return Err(()); }
    if !t[lo + l] { t.set(lo + l, true); *ch = true; }
    proof { lemma_in_t(t@, off@, (off@.len() - 1) as nat, i as int, l as int); }
    Ok(())
}

/// Sets `hit` bit `j` if unset.
pub fn need_h(h: &mut Vec<bool>, j: usize, ch: &mut bool)
    requires j < old(h)@.len(),
    ensures final(h)@.len() == old(h)@.len(), *old(ch) ==> *final(ch), !*final(ch) ==> final(h)@ == old(h)@, final(h)@[j as int],
{
    if !h[j] { h.set(j, true); *ch = true; }
}

/// The common premises of a pass over fn `i` (body `b`).
pub open spec fn pass_pre(m: MirCrate, pol: Policy, tp: TPol, tabs: Seq<FnTab>, off: Seq<usize>, t: Seq<bool>, h: Seq<bool>, o: Seq<bool>) -> bool {
    tabs_ok(m, pol, tp, tabs, off, t.len()) && h.len() == tabs.len() && o.len() == tabs.len()
}

/// `x` is set in `v` (in range).
pub fn bit(v: &Vec<bool>, x: usize) -> (r: bool)
    ensures r == (x < v@.len() && v@[x as int]),
{
    x < v.len() && v[x]
}

#[allow(unused_variables)]
fn st_pass(Ghost(m): Ghost<MirCrate>, Ghost(pol): Ghost<Policy>, Ghost(tp): Ghost<TPol>, tabs: &Vec<FnTab>, off: &Vec<usize>,
    i: usize, b: &Body, s: &Statement, lr: bool, t: &mut Vec<bool>, ch: &mut bool) -> (r: Result<(), ()>)
    requires tabs_ok(m, pol, tp, tabs@, off@, old(t)@.len()), i < tabs@.len(), tabs@[i as int].analysed, inst_body(m, i as nat) == Some(*b),
        lr == stmt_lr(m, tp, *b, *s),
    ensures final(t)@.len() == old(t)@.len(), *old(ch) ==> *final(ch), !*final(ch) ==> final(t)@ == old(t)@,
        r is Ok && !*final(ch) ==> stmt_closed(m, tp, tview(final(t)@, off@), i as nat, *b, *s),
{
    match &s.kind {
        StatementKind::Assign(p, rv) => assign_pass(Ghost(m), Ghost(pol), Ghost(tp), tabs, off, i, b, p, rv, lr, t, ch),
        StatementKind::SetDiscriminant { place, variant_index: _ } => {
            let tab = &tabs[i];
            proof { assert(tab_ok(m, pol, tp, i as nat, *tab)); }
            let mut rd: Vec<usize> = Vec::new();
            x_idx_locals(&place.projection, &mut rd);
            proof { assert(nv(rd@) =~= idx_locals(place.projection@)); }
            if !bit(&tab.pb, place.local) && any_x(t, off, i, &rd) { need(t, off, i, place.local, ch)?; }
            proof {
                if !*ch {
                    assert forall|k: int| 0 <= k < idx_locals(place.projection@).len()
                        && in_t(tview(t@, off@), i as int, #[trigger] idx_locals(place.projection@)[k] as int)
                        && !pub_node(m, tp, i as nat, place.local as nat) implies in_t(tview(t@, off@), i as int, place.local as int) by {
                        assert(any_t(tview(t@, off@), i as nat, nv(rd@)));
                    }
                }
            }
            Ok(())
        },
        StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(c)) => cno_pass(Ghost(m), Ghost(pol), Ghost(tp), tabs, off, i, b, c, t, ch),
        _ => Ok(()),
    }
}

/// The assignment rule: the place local takes what the rvalue carries (`rv_carries`, `lr` its `len_read`); when it is
/// tainted and not free, the alias rule taints the rvalue's base locals that `alias_ok` allows.
#[allow(unused_variables)]
fn assign_pass(Ghost(m): Ghost<MirCrate>, Ghost(pol): Ghost<Policy>, Ghost(tp): Ghost<TPol>, tabs: &Vec<FnTab>, off: &Vec<usize>,
    i: usize, b: &Body, p: &Place, rv: &Rvalue, lr: bool, t: &mut Vec<bool>, ch: &mut bool) -> (r: Result<(), ()>)
    requires tabs_ok(m, pol, tp, tabs@, off@, old(t)@.len()), i < tabs@.len(), tabs@[i as int].analysed, inst_body(m, i as nat) == Some(*b),
        lr == (len_read(m, tp, *b, *rv) || len_borrow(m, tp, *b, *rv)),
    ensures final(t)@.len() == old(t)@.len(), *old(ch) ==> *final(ch), !*final(ch) ==> final(t)@ == old(t)@,
        r is Ok && !*final(ch) ==> stmt_closed(m, tp, tview(final(t)@, off@), i as nat, *b, Statement { kind: StatementKind::Assign(*p, *rv), span: 0 }),
{
    let tab = &tabs[i];
    proof { assert(tab_ok(m, pol, tp, i as nat, *tab)); }
    let mut fl: Vec<usize> = Vec::new();
    match rv {
        Rvalue::Use(o, _) => { if lr { x_op_idx(o, &mut fl); } else { x_rv_flows(rv, &mut fl); } },
        Rvalue::AddressOf(_, q) | Rvalue::Ref(_, _, q) | Rvalue::Reborrow(_, _, q) => {
            if lr { x_idx_locals(&q.projection, &mut fl); } else { x_rv_flows(rv, &mut fl); }
        },
        _ => x_rv_flows(rv, &mut fl),
    }
    proof { assert(nv(fl@) == rv_carries(m, tp, *b, *rv)); }
    x_idx_locals(&p.projection, &mut fl);
    let rd = x_rv_bases(rv);
    let brw = matches!(rv, Rvalue::AddressOf(_, _) | Rvalue::Ref(_, _, _) | Rvalue::Reborrow(_, _, _));
    proof { assert(brw == rv_borrow(*rv)); }
    let pj = x_rv_proj(rv);
    let dl = p.local;
    let ghost tv0 = tview(t@, off@);
    let pd = bit(&tab.pb, dl);
    let an = any_x(t, off, i, &fl);
    if !pd && an { need(t, off, i, dl, ch)?; }
    proof {
        if !*ch {
            assert(t@ == old(t)@);
            if !pd && an { assert(in_t(tv0, i as int, dl as int)); }
        }
    }
    let ghost ch1 = *ch;
    let back = !bit(&tab.fr, dl) && get(t, off, i, dl);
    if back {
        let mut k: usize = 0;
        while k < rd.len()
            invariant k <= rd@.len(), nv(rd@) == rv_bases(*rv), brw == rv_borrow(*rv), pj == rv_proj(*rv),
                tabs_ok(m, pol, tp, tabs@, off@, old(t)@.len()), t@.len() == old(t)@.len(), i < tabs@.len(), *tab == tabs@[i as int],
                tabs@[i as int].analysed, inst_body(m, i as nat) == Some(*b),
                *old(ch) ==> *ch, ch1 ==> *ch, !*ch ==> t@ == old(t)@,
                !*ch ==> forall|q: int| 0 <= q < k && alias_ok(m, *b, *rv, #[trigger] rv_bases(*rv)[q]) && !pub_node(m, tp, i as nat, rv_bases(*rv)[q])
                    ==> in_t(tview(t@, off@), i as int, rv_bases(*rv)[q] as int),
            decreases rd.len() - k,
        {
            let x = rd[k];
            proof { assert(nv(rd@)[k as int] == x as nat); assert(tab_ok(m, pol, tp, i as nat, *tab)); }
            if (brw || pj || !bit(&tab.fr, x)) && !bit(&tab.pb, x) { need(t, off, i, x, ch)?; }
            k += 1;
        }
    }
    proof {
        if !*ch {
            assert(!ch1);
            let tv = tview(t@, off@);
            assert(tv == tv0);
            let rr = rv_carries(m, tp, *b, *rv) + idx_locals(p.projection@);
            assert(nv(fl@) == rr);
            if pd { assert(tab.pb@[dl as int]); assert(pub_node(m, tp, i as nat, dl as nat)); }
            assert forall|k: int| 0 <= k < rr.len() && in_t(tv, i as int, #[trigger] rr[k] as int)
                && !pub_node(m, tp, i as nat, p.local as nat) implies in_t(tv, i as int, p.local as int) by {
                assert(any_t(tv, i as nat, nv(fl@)));
                assert(an);
            }
            if !lfree(m, *b, p.local as nat) && in_t(tv, i as int, p.local as int) {
                assert(back);
            }
        }
    }
    Ok(())
}

/// The operand's base local, if it has one.
fn x_base(o: &Operand) -> (r: Option<usize>)
    ensures match r { Some(l) => op_base(*o) == seq![l as nat], None => op_base(*o) == Seq::<nat>::empty() },
{
    match o { Operand::Copy(p) | Operand::Move(p) => Some(p.local), _ => None }
}

/// The `copy_nonoverlapping` rule (`cno_closed`).
#[allow(unused_variables)]
fn cno_pass(Ghost(m): Ghost<MirCrate>, Ghost(pol): Ghost<Policy>, Ghost(tp): Ghost<TPol>, tabs: &Vec<FnTab>, off: &Vec<usize>,
    i: usize, b: &Body, c: &CopyNonOverlapping, t: &mut Vec<bool>, ch: &mut bool) -> (r: Result<(), ()>)
    requires tabs_ok(m, pol, tp, tabs@, off@, old(t)@.len()), i < tabs@.len(), tabs@[i as int].analysed, inst_body(m, i as nat) == Some(*b),
    ensures final(t)@.len() == old(t)@.len(), *old(ch) ==> *final(ch), !*final(ch) ==> final(t)@ == old(t)@,
        r is Ok && !*final(ch) ==> cno_closed(m, tp, tview(final(t)@, off@), i as nat, *b, *c),
{
    let tab = &tabs[i];
    proof { assert(tab_ok(m, pol, tp, i as nat, *tab)); }
    let mut fl: Vec<usize> = Vec::new();
    x_op_locals(&c.src, &mut fl);
    x_op_idx(&c.dst, &mut fl);
    x_op_locals(&c.count, &mut fl);
    proof { assert(nv(fl@) =~= cno_in(*c)); }
    let ghost t0 = t@;
    let db = x_base(&c.dst);
    let sb = x_base(&c.src);
    let dpj = x_op_proj(&c.dst);
    let spj = x_op_proj(&c.src);
    if let Some(d) = db {
        if !bit(&tab.pb, d) && any_x(t, off, i, &fl) { need(t, off, i, d, ch)?; }
        if get(t, off, i, d) && (dpj || !bit(&tab.fr, d)) {
            if let Some(x) = sb {
                if (spj || !bit(&tab.fr, x)) && !bit(&tab.pb, x) { need(t, off, i, x, ch)?; }
            }
        }
    }
    proof {
        if !*ch {
            let tv = tview(t@, off@);
            assert(t@ == t0);
            assert forall|dd: int, k: int| 0 <= dd < op_base(c.dst).len() && 0 <= k < cno_in(*c).len()
                && in_t(tv, i as int, #[trigger] cno_in(*c)[k] as int) && !pub_node(m, tp, i as nat, #[trigger] op_base(c.dst)[dd])
                implies in_t(tv, i as int, op_base(c.dst)[dd] as int) by {
                assert(any_t(tv, i as nat, nv(fl@)));
                let d = db.unwrap();
                if (d as int) < tab.pb@.len() && tab.pb@[d as int] { assert(pub_node(m, tp, i as nat, d as nat)); }
            }
            assert forall|dd: int, k: int| 0 <= dd < op_base(c.dst).len() && 0 <= k < op_base(c.src).len()
                && in_t(tv, i as int, #[trigger] op_base(c.dst)[dd] as int) && (!lfree(m, *b, op_base(c.dst)[dd]) || op_proj(c.dst))
                && (!lfree(m, *b, #[trigger] op_base(c.src)[k]) || op_proj(c.src)) && !pub_node(m, tp, i as nat, op_base(c.src)[k])
                implies in_t(tv, i as int, op_base(c.src)[k] as int) by {
                let d = db.unwrap();
                let x = sb.unwrap();
                if (d as int) < tab.fr@.len() && tab.fr@[d as int] { assert(lfree(m, *b, d as nat)); }
                if (x as int) < tab.fr@.len() && tab.fr@[x as int] { assert(lfree(m, *b, x as nat)); }
                if (x as int) < tab.pb@.len() && tab.pb@[x as int] { assert(pub_node(m, tp, i as nat, x as nat)); }
            }
        }
    }
    Ok(())
}

/// The locals of each argument.
pub fn args_locals(args: &Vec<Operand>) -> (r: Vec<Vec<usize>>)
    ensures r@.len() == args@.len(), forall|k: int| 0 <= k < args@.len() ==> nv((#[trigger] r@[k])@) == op_locals(args@[k]),
{
    let mut r: Vec<Vec<usize>> = Vec::new();
    let mut k: usize = 0;
    while k < args.len()
        invariant k <= args@.len(), r@.len() == k, forall|q: int| 0 <= q < k ==> nv((#[trigger] r@[q])@) == op_locals(args@[q]),
        decreases args.len() - k,
    {
        let mut v: Vec<usize> = Vec::new();
        x_op_locals(&args[k], &mut v);
        proof { assert(nv(v@) =~= op_locals(args@[k as int])); }
        r.push(v);
        k += 1;
    }
    r
}

/// Which arguments carry taint (exec: implied by `carries`).
pub fn carries_x(Ghost(m): Ghost<MirCrate>, Ghost(pol): Ghost<Policy>, Ghost(tp): Ghost<TPol>, tabs: &Vec<FnTab>, off: &Vec<usize>, t: &Vec<bool>,
    i: usize, Ghost(func): Ghost<Operand>, Ghost(args): Ghost<Seq<Operand>>, al: &Vec<Vec<usize>>, tgt: Option<usize>) -> (r: Vec<bool>)
    requires tabs_ok(m, pol, tp, tabs@, off@, t@.len()), i < tabs@.len(), al@.len() == args.len(),
        forall|k: int| 0 <= k < args.len() ==> nv((#[trigger] al@[k])@) == op_locals(args[k]),
        on(tgt) == call_target(m, func, args.len()), tgt matches Some(j) ==> j < tabs@.len(),
    ensures r@.len() == al@.len(), forall|k: int| 0 <= k < args.len() && #[trigger] carries(m, tp, tview(t@, off@), i as nat, func, args, k) ==> r@[k],
        forall|k: int| 0 <= k < r@.len() && #[trigger] r@[k] ==> any_t(tview(t@, off@), i as nat, op_locals(args[k])),
{
    let mut r: Vec<bool> = Vec::new();
    let mut k: usize = 0;
    while k < al.len()
        invariant k <= al@.len(), r@.len() == k, tabs_ok(m, pol, tp, tabs@, off@, t@.len()), i < tabs@.len(), al@.len() == args.len(),
            forall|q: int| 0 <= q < args.len() ==> nv((#[trigger] al@[q])@) == op_locals(args[q]),
            on(tgt) == call_target(m, func, args.len()), tgt matches Some(j) ==> j < tabs@.len(),
            forall|q: int| 0 <= q < k && #[trigger] carries(m, tp, tview(t@, off@), i as nat, func, args, q) ==> r@[q],
            forall|q: int| 0 <= q < k && #[trigger] r@[q] ==> any_t(tview(t@, off@), i as nat, op_locals(args[q])),
        decreases al.len() - k,
    {
        let a = any_x(t, off, i, &al[k]);
        let blocked = match tgt {
            Some(j) => {
                proof { assert(tab_ok(m, pol, tp, j as nat, tabs@[j as int])); }
                tabs[j].has_body && bit(&tabs[j].pb, k + 1)
            },
            None => false,
        };
        r.push(a && !blocked);
        k += 1;
    }
    r
}

/// The argument-writeback part of the call rule: every non-free, non-public argument local set.
#[allow(unused_variables)]
fn args_back(Ghost(m): Ghost<MirCrate>, Ghost(pol): Ghost<Policy>, Ghost(tp): Ghost<TPol>, tabs: &Vec<FnTab>, off: &Vec<usize>,
    i: usize, b: &Body, Ghost(args): Ghost<Seq<Operand>>, al: &Vec<Vec<usize>>, t: &mut Vec<bool>, ch: &mut bool) -> (r: Result<(), ()>)
    requires tabs_ok(m, pol, tp, tabs@, off@, old(t)@.len()), i < tabs@.len(), tabs@[i as int].analysed, inst_body(m, i as nat) == Some(*b),
        al@.len() == args.len(), forall|q: int| 0 <= q < args.len() ==> nv((#[trigger] al@[q])@) == op_locals(args[q]),
    ensures final(t)@.len() == old(t)@.len(), *old(ch) ==> *final(ch), !*final(ch) ==> final(t)@ == old(t)@,
        r is Ok && !*final(ch) ==> forall|k: int, q: int| 0 <= k < args.len() && 0 <= q < op_locals(args[k]).len()
            && !lfree(m, *b, #[trigger] op_locals(args[k])[q]) && !pub_node(m, tp, i as nat, op_locals(args[k])[q])
            ==> in_t(tview(final(t)@, off@), i as int, op_locals(args[k])[q] as int),
{
    let tab = &tabs[i];
    proof { assert(tab_ok(m, pol, tp, i as nat, *tab)); }
    let mut k: usize = 0;
    while k < al.len()
        invariant k <= al@.len(), al@.len() == args.len(), forall|q: int| 0 <= q < args.len() ==> nv((#[trigger] al@[q])@) == op_locals(args[q]),
            tabs_ok(m, pol, tp, tabs@, off@, old(t)@.len()), t@.len() == old(t)@.len(), i < tabs@.len(), *tab == tabs@[i as int],
            tabs@[i as int].analysed, inst_body(m, i as nat) == Some(*b),
            *old(ch) ==> *ch, !*ch ==> t@ == old(t)@,
            !*ch ==> forall|kk: int, q: int| 0 <= kk < k && 0 <= q < op_locals(args[kk]).len()
                && !lfree(m, *b, #[trigger] op_locals(args[kk])[q]) && !pub_node(m, tp, i as nat, op_locals(args[kk])[q])
                ==> in_t(tview(t@, off@), i as int, op_locals(args[kk])[q] as int),
        decreases al.len() - k,
    {
        let ls = &al[k];
        let mut q: usize = 0;
        while q < ls.len()
            invariant q <= ls@.len(), k < al@.len(), *ls == al@[k as int], nv(ls@) == op_locals(args[k as int]),
                tabs_ok(m, pol, tp, tabs@, off@, old(t)@.len()), t@.len() == old(t)@.len(), i < tabs@.len(), *tab == tabs@[i as int],
                tabs@[i as int].analysed, inst_body(m, i as nat) == Some(*b),
                *old(ch) ==> *ch, !*ch ==> t@ == old(t)@,
                !*ch ==> forall|kk: int, qq: int| 0 <= kk < k && 0 <= qq < op_locals(args[kk]).len()
                    && !lfree(m, *b, #[trigger] op_locals(args[kk])[qq]) && !pub_node(m, tp, i as nat, op_locals(args[kk])[qq])
                    ==> in_t(tview(t@, off@), i as int, op_locals(args[kk])[qq] as int),
                !*ch ==> forall|qq: int| 0 <= qq < q && !lfree(m, *b, #[trigger] op_locals(args[k as int])[qq])
                    && !pub_node(m, tp, i as nat, op_locals(args[k as int])[qq])
                    ==> in_t(tview(t@, off@), i as int, op_locals(args[k as int])[qq] as int),
            decreases ls.len() - q,
        {
            let x = ls[q];
            proof { assert(nv(ls@)[q as int] == x as nat); }
            if !bit(&tab.fr, x) && !bit(&tab.pb, x) { need(t, off, i, x, ch)?; }
            q += 1;
        }
        k += 1;
    }
    Ok(())
}

/// The callee part of the call rule: `hit` and the callee's parameter for each carrying argument.
fn callee_in(Ghost(m): Ghost<MirCrate>, Ghost(pol): Ghost<Policy>, Ghost(tp): Ghost<TPol>, tabs: &Vec<FnTab>, off: &Vec<usize>,
    cr: &Vec<bool>, j: usize, t: &mut Vec<bool>, h: &mut Vec<bool>, ch: &mut bool) -> (r: Result<(), ()>)
    requires tabs_ok(m, pol, tp, tabs@, off@, old(t)@.len()), old(h)@.len() == tabs@.len(), j < tabs@.len(),
    ensures final(t)@.len() == old(t)@.len(), final(h)@.len() == old(h)@.len(), *old(ch) ==> *final(ch),
        !*final(ch) ==> final(t)@ == old(t)@ && final(h)@ == old(h)@,
        r is Ok && !*final(ch) ==> forall|q: int| 0 <= q < cr@.len() && #[trigger] cr@[q] ==> final(h)@[j as int]
            && (inst_body(m, j as nat) is Some ==> in_t(tview(final(t)@, off@), j as int, q + 1)),
{
    proof { assert(tab_ok(m, pol, tp, j as nat, tabs@[j as int])); }
    let mut k: usize = 0;
    while k < cr.len()
        invariant k <= cr@.len(), j < tabs@.len(), tabs_ok(m, pol, tp, tabs@, off@, old(t)@.len()), old(h)@.len() == tabs@.len(),
            t@.len() == old(t)@.len(), h@.len() == old(h)@.len(), *old(ch) ==> *ch, !*ch ==> t@ == old(t)@ && h@ == old(h)@,
            tab_ok(m, pol, tp, j as nat, tabs@[j as int]),
            !*ch ==> forall|q: int| 0 <= q < k && #[trigger] cr@[q] ==> h@[j as int]
                && (inst_body(m, j as nat) is Some ==> in_t(tview(t@, off@), j as int, q + 1)),
        decreases cr.len() - k,
    {
        if cr[k] {
            need_h(h, j, ch);
            if tabs[j].has_body {
                if k >= usize::MAX - 1 { return Err(()); }
                need(t, off, j, k + 1, ch)?;
            }
        }
        k += 1;
    }
    Ok(())
}

/// The call rule at one call site.
#[allow(unused_variables)]
fn call_pass(Ghost(m): Ghost<MirCrate>, Ghost(pol): Ghost<Policy>, Ghost(tp): Ghost<TPol>, tabs: &Vec<FnTab>, off: &Vec<usize>,
    i: usize, b: &Body, func: &Operand, args: &Vec<Operand>, dest: &Place, cal: Option<usize>, tgt: Option<usize>,
    t: &mut Vec<bool>, o: &Vec<bool>, h: &mut Vec<bool>, ch: &mut bool) -> (r: Result<(), ()>)
    requires pass_pre(m, pol, tp, tabs@, off@, old(t)@, old(h)@, o@), i < tabs@.len(), tabs@[i as int].analysed, inst_body(m, i as nat) == Some(*b),
        match cal { Some(j) => callee_of(m, *func) matches Some((j2, _)) && j2 == j as nat && j < tabs@.len(), None => callee_of(m, *func) is None },
        on(tgt) == call_target(m, *func, args@.len()), tgt matches Some(j) ==> j < tabs@.len(),
    ensures final(t)@.len() == old(t)@.len(), final(h)@.len() == old(h)@.len(), *old(ch) ==> *final(ch), !*final(ch) ==> final(t)@ == old(t)@ && final(h)@ == old(h)@,
        r is Ok && !*final(ch) ==> call_closed(m, pol, tp, tview(final(t)@, off@), o@, final(h)@, i as nat, *b, *func, args@, *dest),
{
    let tab = &tabs[i];
    proof { assert(tab_ok(m, pol, tp, i as nat, *tab)); }
    let ghost tv0 = tview(t@, off@);
    let al = args_locals(args);
    let mut fl: Vec<usize> = Vec::new();
    x_op_locals(func, &mut fl);
    proof { assert(nv(fl@) =~= op_locals(*func)); }
    let cr = carries_x(Ghost(m), Ghost(pol), Ghost(tp), tabs, off, t, i, Ghost(*func), Ghost(args@), &al, tgt);
    let mut tin = any_x(t, off, i, &fl);
    let mut k: usize = 0;
    while k < cr.len()
        invariant k <= cr@.len(), cr@.len() == args@.len(),
            (any_t(tv0, i as nat, op_locals(*func)) || exists|q: int| 0 <= q < k && #[trigger] cr@[q]) ==> tin,
        decreases cr.len() - k,
    {
        if cr[k] { tin = true; }
        k += 1;
    }
    proof {
        if call_in(m, tp, tv0, i as nat, *func, args@) {
            if !any_t(tv0, i as nat, op_locals(*func)) {
                let q = choose|q: int| 0 <= q < args@.len() && #[trigger] carries(m, tp, tv0, i as nat, *func, args@, q);
                assert(cr@[q]);
            }
        }
    }
    let org = match cal { Some(j) => o[j], None => false };
    let d = dest.local;
    let ri = (tin || org) && match tgt {
        Some(j) => {
            proof { assert(tab_ok(m, pol, tp, j as nat, tabs@[j as int])); }
            !tabs[j].vr && (!tabs[j].fo || get(t, off, j, 0))
        },
        None => true,
    };
    if ri && !bit(&tab.pb, d) { need(t, off, i, d, ch)?; }
    let c2 = tin || org || (get(t, off, i, d) && !bit(&tab.fr, d));
    if c2 { args_back(Ghost(m), Ghost(pol), Ghost(tp), tabs, off, i, b, Ghost(args@), &al, t, ch)?; }
    if let Some(j) = tgt { callee_in(Ghost(m), Ghost(pol), Ghost(tp), tabs, off, &cr, j, t, h, ch)?; }
    proof {
        if !*ch {
            assert(t@ == old(t)@ && h@ == old(h)@);
            assert(tview(t@, off@) == tv0);
            assert(call_orig(m, o@, *func) == org);
            if !lfree(m, *b, d as nat) && in_t(tv0, i as int, d as int) { assert(c2); }
            if ret_in(m, pol, tp, tv0, o@, i as nat, *func, args@) && !pub_node(m, tp, i as nat, d as nat) {
                assert(ri);
                assert(in_t(tv0, i as int, d as int));
            }
        }
    }
    Ok(())
}

#[allow(unused_variables)]
fn drop_pass(Ghost(m): Ghost<MirCrate>, Ghost(pol): Ghost<Policy>, Ghost(tp): Ghost<TPol>, tabs: &Vec<FnTab>, off: &Vec<usize>,
    i: usize, b: &Body, place: &Place, d: Option<Option<usize>>, df: bool, t: &mut Vec<bool>, o: &Vec<bool>, h: &mut Vec<bool>, ch: &mut bool) -> (r: Result<(), ()>)
    requires pass_pre(m, pol, tp, tabs@, off@, old(t)@, old(h)@, o@), i < tabs@.len(), tabs@[i as int].analysed, inst_body(m, i as nat) == Some(*b),
        match d { Some(g) => drop_target(m, *b, *place) == Some(on(g)), None => drop_target(m, *b, *place) is None },
        d matches Some(Some(g)) ==> g < tabs@.len(), df ==> dfree(m, *b, *place),
    ensures final(t)@.len() == old(t)@.len(), final(h)@.len() == old(h)@.len(), *old(ch) ==> *final(ch), !*final(ch) ==> final(t)@ == old(t)@ && final(h)@ == old(h)@,
        r is Ok && !*final(ch) ==> drop_closed(m, tp, tview(final(t)@, off@), o@, final(h)@, i as nat, *b, *place),
{
    let mut pl: Vec<usize> = Vec::new();
    x_place_locals(place, &mut pl);
    proof { assert(nv(pl@) =~= place_locals(*place)); }
    let tab = &tabs[i];
    proof { assert(tab_ok(m, pol, tp, i as nat, *tab)); }
    if let Some(Some(g)) = d {
        let any = any_x(t, off, i, &pl);
        if (any || o[g]) && !df && !bit(&tab.pb, place.local) { need(t, off, i, place.local, ch)?; }
        if any {
            need_h(h, g, ch);
            proof { assert(tab_ok(m, pol, tp, g as nat, tabs@[g as int])); }
            if tabs[g].has_body && !bit(&tabs[g].pb, 1) { need(t, off, g, 1, ch)?; }
        }
    }
    Ok(())
}

/// The rules of one block: its statements, then its terminator.
fn block_pass(Ghost(m): Ghost<MirCrate>, Ghost(pol): Ghost<Policy>, Ghost(tp): Ghost<TPol>, tabs: &Vec<FnTab>, off: &Vec<usize>,
    i: usize, b: &Body, bb: usize, t: &mut Vec<bool>, o: &Vec<bool>, h: &mut Vec<bool>, ch: &mut bool) -> (r: Result<(), ()>)
    requires pass_pre(m, pol, tp, tabs@, off@, old(t)@, old(h)@, o@), i < tabs@.len(), tabs@[i as int].analysed, inst_body(m, i as nat) == Some(*b),
        bb < b.blocks@.len(),
    ensures final(t)@.len() == old(t)@.len(), final(h)@.len() == old(h)@.len(), *old(ch) ==> *final(ch), !*final(ch) ==> final(t)@ == old(t)@ && final(h)@ == old(h)@,
        r is Ok && !*final(ch) ==> (forall|k: int| 0 <= k < b.blocks@[bb as int].statements@.len()
                ==> stmt_closed(m, tp, tview(final(t)@, off@), i as nat, *b, #[trigger] b.blocks@[bb as int].statements@[k]))
            && term_closed(m, pol, tp, tview(final(t)@, off@), o@, final(h)@, i as nat, *b, b.blocks@[bb as int].terminator.kind),
{
    let tab = &tabs[i];
    proof { assert(tab_ok(m, pol, tp, i as nat, *tab)); }
    let ss = &b.blocks[bb].statements;
    let mut k: usize = 0;
    while k < ss.len()
        invariant k <= ss@.len(), bb < b.blocks@.len(), *ss == b.blocks@[bb as int].statements,
            pass_pre(m, pol, tp, tabs@, off@, old(t)@, old(h)@, o@), i < tabs@.len(), tabs@[i as int].analysed, inst_body(m, i as nat) == Some(*b),
            t@.len() == old(t)@.len(), h@ == old(h)@, *old(ch) ==> *ch, !*ch ==> t@ == old(t)@,
            !*ch ==> forall|q: int| 0 <= q < k ==> stmt_closed(m, tp, tview(t@, off@), i as nat, *b, #[trigger] ss@[q]),
        decreases ss.len() - k,
    {
        proof {
            assert(tab_ok(m, pol, tp, i as nat, tabs@[i as int]));
            assert(lr_ok(m, tp, *b, tabs@[i as int].lr@));
            assert(tabs@[i as int].lr@[bb as int]@.len() == ss@.len());
        }
        st_pass(Ghost(m), Ghost(pol), Ghost(tp), tabs, off, i, b, &ss[k], tabs[i].lr[bb][k], t, ch)?;
        k += 1;
    }
    proof { assert(tgt_ok(m, *b, b.blocks@[bb as int].terminator.kind, tab.tg@[bb as int])); }
    match &b.blocks[bb].terminator.kind {
        TerminatorKind::Call { func, args, destination, .. } => {
            let (cal, tgt) = match &tab.tg[bb] { Tgt::Call { cal, tgt } => (*cal, *tgt), _ => { proof { assert(false); } (None, None) } };
            call_pass(Ghost(m), Ghost(pol), Ghost(tp), tabs, off, i, b, func, args, destination, cal, tgt, t, o, h, ch)?;
        },
        TerminatorKind::Drop { place, .. } => {
            let (d, df) = match &tab.tg[bb] { Tgt::Drop { d, df } => (*d, *df), _ => { proof { assert(false); } (None, false) } };
            drop_pass(Ghost(m), Ghost(pol), Ghost(tp), tabs, off, i, b, place, d, df, t, o, h, ch)?;
        },
        _ => {},
    }
    Ok(())
}

/// The opaque rule: a body with an opaque statement that holds a tainted node taints every non-public local.
#[allow(unused_variables)]
fn opq_pass(Ghost(m): Ghost<MirCrate>, Ghost(pol): Ghost<Policy>, Ghost(tp): Ghost<TPol>, tabs: &Vec<FnTab>, off: &Vec<usize>,
    i: usize, b: &Body, t: &mut Vec<bool>, ch: &mut bool) -> (r: Result<(), ()>)
    requires tabs_ok(m, pol, tp, tabs@, off@, old(t)@.len()), i < tabs@.len(), inst_body(m, i as nat) == Some(*b),
    ensures final(t)@.len() == old(t)@.len(), *old(ch) ==> *final(ch), !*final(ch) ==> final(t)@ == old(t)@,
        r is Ok && !*final(ch) ==> (body_opq(*b) && (exists|l: int| in_t(tview(final(t)@, off@), i as int, l)) ==>
            forall|l: int| 0 <= l < b.locals@.len() && !pub_node(m, tp, i as nat, l as nat) ==> in_t(tview(final(t)@, off@), i as int, l)),
{
    let tab = &tabs[i];
    proof { assert(tab_ok(m, pol, tp, i as nat, *tab)); }
    if !tab.opq { return Ok(()); }
    let mut any = false;
    let mut l: usize = 0;
    while l < tab.nloc
        invariant l <= tab.nloc, tabs_ok(m, pol, tp, tabs@, off@, t@.len()), i < tabs@.len(), *tab == tabs@[i as int],
            !any ==> forall|q: int| 0 <= q < l ==> !in_t(tview(t@, off@), i as int, q),
        decreases tab.nloc - l,
    {
        if get(t, off, i, l) { any = true; }
        l += 1;
    }
    if !any {
        proof {
            assert forall|q: int| !in_t(tview(t@, off@), i as int, q) by {
                lemma_in_t(t@, off@, (off@.len() - 1) as nat, i as int, q);
            }
        }
        return Ok(());
    }
    let mut l: usize = 0;
    while l < tab.nloc
        invariant l <= tab.nloc, tabs_ok(m, pol, tp, tabs@, off@, old(t)@.len()), t@.len() == old(t)@.len(), i < tabs@.len(), *tab == tabs@[i as int],
            *old(ch) ==> *ch, !*ch ==> t@ == old(t)@,
            !*ch ==> forall|q: int| 0 <= q < l && !pub_node(m, tp, i as nat, q as nat) ==> in_t(tview(t@, off@), i as int, q),
        decreases tab.nloc - l,
    {
        if !bit(&tab.pb, l) { need(t, off, i, l, ch)?; }
        l += 1;
    }
    Ok(())
}

/// One pass over analysed fn `i`'s blocks and the opaque rule.
fn fn_pass(Ghost(m): Ghost<MirCrate>, Ghost(pol): Ghost<Policy>, Ghost(tp): Ghost<TPol>, tabs: &Vec<FnTab>, off: &Vec<usize>,
    i: usize, b: &Body, t: &mut Vec<bool>, o: &Vec<bool>, h: &mut Vec<bool>, ch: &mut bool) -> (r: Result<(), ()>)
    requires pass_pre(m, pol, tp, tabs@, off@, old(t)@, old(h)@, o@), i < tabs@.len(), tabs@[i as int].analysed, inst_body(m, i as nat) == Some(*b),
    ensures final(t)@.len() == old(t)@.len(), final(h)@.len() == old(h)@.len(), *old(ch) ==> *final(ch), !*final(ch) ==> final(t)@ == old(t)@ && final(h)@ == old(h)@,
        r is Ok && !*final(ch) ==> fn_closed(m, pol, tp, tview(final(t)@, off@), o@, final(h)@, i as nat, *b),
{
    let mut bb: usize = 0;
    while bb < b.blocks.len()
        invariant bb <= b.blocks@.len(), pass_pre(m, pol, tp, tabs@, off@, old(t)@, old(h)@, o@), i < tabs@.len(),
            tabs@[i as int].analysed, inst_body(m, i as nat) == Some(*b), t@.len() == old(t)@.len(), h@.len() == old(h)@.len(),
            *old(ch) ==> *ch, !*ch ==> t@ == old(t)@ && h@ == old(h)@,
            !*ch ==> forall|x: int, k: int| 0 <= x < bb && 0 <= k < b.blocks@[x].statements@.len()
                ==> stmt_closed(m, tp, tview(t@, off@), i as nat, *b, #[trigger] b.blocks@[x].statements@[k]),
            !*ch ==> forall|x: int| 0 <= x < bb ==> term_closed(m, pol, tp, tview(t@, off@), o@, h@, i as nat, *b, #[trigger] b.blocks@[x].terminator.kind),
        decreases b.blocks.len() - bb,
    {
        block_pass(Ghost(m), Ghost(pol), Ghost(tp), tabs, off, i, b, bb, t, o, h, ch)?;
        bb += 1;
    }
    opq_pass(Ghost(m), Ghost(pol), Ghost(tp), tabs, off, i, b, t, ch)?;
    Ok(())
}

/// The sources of fn `i` set.
fn src_pass(Ghost(m): Ghost<MirCrate>, Ghost(pol): Ghost<Policy>, Ghost(tp): Ghost<TPol>, tabs: &Vec<FnTab>, off: &Vec<usize>,
    i: usize, t: &mut Vec<bool>, ch: &mut bool) -> (r: Result<(), ()>)
    requires tabs_ok(m, pol, tp, tabs@, off@, old(t)@.len()), i < tabs@.len(),
    ensures final(t)@.len() == old(t)@.len(), *old(ch) ==> *final(ch), !*final(ch) ==> final(t)@ == old(t)@,
        r is Ok && !*final(ch) ==> forall|l: nat| #[trigger] src_node(m, tp, i as nat, l) ==> in_t(tview(final(t)@, off@), i as int, l as int),
{
    let tab = &tabs[i];
    proof { assert(tab_ok(m, pol, tp, i as nat, *tab)); }
    let mut l: usize = 0;
    while l < tab.nloc
        invariant l <= tab.nloc, i < tabs@.len(), *tab == tabs@[i as int], tabs_ok(m, pol, tp, tabs@, off@, old(t)@.len()),
            t@.len() == old(t)@.len(), *old(ch) ==> *ch, !*ch ==> t@ == old(t)@,
            !*ch ==> forall|q: int| 0 <= q < l && tab.sn@[q] ==> in_t(tview(t@, off@), i as int, q),
        decreases tab.nloc - l,
    {
        if tab.sn[l] { need(t, off, i, l, ch)?; }
        l += 1;
    }
    Ok(())
}

/// One pass over every fn: the sources, and each analysed fn's rules.
fn all_pass(m: &MirCrate, Ghost(pol): Ghost<Policy>, Ghost(tp): Ghost<TPol>, tabs: &Vec<FnTab>, off: &Vec<usize>,
    t: &mut Vec<bool>, o: &Vec<bool>, h: &mut Vec<bool>) -> (r: Result<bool, ()>)
    requires pass_pre(*m, pol, tp, tabs@, off@, old(t)@, old(h)@, o@),
    ensures final(t)@.len() == old(t)@.len(), final(h)@.len() == old(h)@.len(),
        r matches Ok(ch) && !ch ==> final(t)@ == old(t)@ && final(h)@ == old(h)@
            && (forall|i: nat, l: nat| #[trigger] src_node(*m, tp, i, l) ==> in_t(tview(final(t)@, off@), i as int, l as int))
            && (forall|i: nat| i < m.insts@.len() && #[trigger] analysed(*m, pol, i) ==> fn_closed(*m, pol, tp, tview(final(t)@, off@), o@, final(h)@, i, inst_body(*m, i)->Some_0)),
{
    let mut ch = false;
    let mut i: usize = 0;
    while i < tabs.len()
        invariant i <= tabs@.len(), pass_pre(*m, pol, tp, tabs@, off@, old(t)@, old(h)@, o@), t@.len() == old(t)@.len(), h@.len() == old(h)@.len(),
            !ch ==> t@ == old(t)@ && h@ == old(h)@,
            !ch ==> forall|ii: nat, l: nat| ii < i && #[trigger] src_node(*m, tp, ii, l) ==> in_t(tview(t@, off@), ii as int, l as int),
            !ch ==> forall|ii: nat| ii < i && #[trigger] analysed(*m, pol, ii) ==> fn_closed(*m, pol, tp, tview(t@, off@), o@, h@, ii, inst_body(*m, ii)->Some_0),
        decreases tabs.len() - i,
    {
        let tab = &tabs[i];
        proof { assert(tab_ok(*m, pol, tp, i as nat, *tab)); }
        if src_pass(Ghost(*m), Ghost(pol), Ghost(tp), tabs, off, i, t, &mut ch).is_err() { return Err(()); }
        if tab.analysed {
            let b = match x_inst_body(m, i) { Some(b) => b, None => { proof { assert(false); } return Err(()); } };
            if fn_pass(Ghost(*m), Ghost(pol), Ghost(tp), tabs, off, i, b, t, o, h, &mut ch).is_err() { return Err(()); }
        }
        proof {
            if !ch {
                assert forall|ii: nat, l: nat| ii < i + 1 && #[trigger] src_node(*m, tp, ii, l) implies in_t(tview(t@, off@), ii as int, l as int) by {
                    if ii == i as nat {} else {}
                }
                assert forall|ii: nat| ii < i + 1 && #[trigger] analysed(*m, pol, ii) implies fn_closed(*m, pol, tp, tview(t@, off@), o@, h@, ii, inst_body(*m, ii)->Some_0) by {
                    if ii == i as nat { assert(tab.analysed); }
                }
            }
        }
        i += 1;
    }
    proof {
        if !ch {
            assert forall|ii: nat, l: nat| #[trigger] src_node(*m, tp, ii, l) implies in_t(tview(t@, off@), ii as int, l as int) by {
                if ii >= tabs@.len() {
                    let k = choose|k: int| 0 <= k < tp.sources@.len() && entry_node(*m, #[trigger] pv(tp.sources@)[k], ii, l);
                }
            }
        }
    }
    Ok(ch)
}

/// One pass of `orig`.
fn o_pass(Ghost(m): Ghost<MirCrate>, Ghost(pol): Ghost<Policy>, Ghost(tp): Ghost<TPol>, tabs: &Vec<FnTab>, Ghost(off): Ghost<Seq<usize>>,
    Ghost(tl): Ghost<nat>, o: &mut Vec<bool>) -> (ch: bool)
    requires tabs_ok(m, pol, tp, tabs@, off, tl), old(o)@.len() == tabs@.len(),
    ensures final(o)@.len() == old(o)@.len(), !ch ==> final(o)@ == old(o)@ && orig_closed(m, tp, final(o)@),
{
    let ghost o0 = o@;
    let mut ch = false;
    let mut i: usize = 0;
    while i < tabs.len()
        invariant i <= tabs@.len(), tabs_ok(m, pol, tp, tabs@, off, tl), o@.len() == tabs@.len(), !ch ==> o@ == o0,
            !ch ==> forall|ii: nat| ii < i && #[trigger] src_fn(m, tp, ii) ==> o@[ii as int],
            !ch ==> forall|ii: nat, j: nat| ii < i && j < m.insts@.len() && o@[j as int] && #[trigger] calls_to(m, ii, j) ==> o@[ii as int],
        decreases tabs.len() - i,
    {
        let tab = &tabs[i];
        proof { assert(tab_ok(m, pol, tp, i as nat, *tab)); }
        if !o[i] {
            let mut s = false;
            let mut l: usize = 0;
            while l < tab.nloc
                invariant l <= tab.nloc, *tab == tabs@[i as int], tab.sn@.len() == tab.nloc,
                    !s ==> forall|q: int| 0 <= q < l ==> !tab.sn@[q],
                decreases tab.nloc - l,
            {
                if tab.sn[l] { s = true; }
                l += 1;
            }
            let mut bb: usize = 0;
            while bb < tab.tg.len()
                invariant bb <= tab.tg@.len(), *tab == tabs@[i as int], tabs_ok(m, pol, tp, tabs@, off, tl), i < tabs@.len(), o@.len() == tabs@.len(),
                    tab.sn@.len() == tab.nloc, !s ==> forall|q: int| 0 <= q < tab.nloc ==> !tab.sn@[q],
                    !s ==> forall|x: int| 0 <= x < bb ==> match #[trigger] tab.tg@[x] {
                        Tgt::Call { cal, tgt: _ } => !(cal matches Some(j) && j < o@.len() && o@[j as int]),
                        Tgt::Drop { d, .. } => !(d matches Some(Some(g)) && g < o@.len() && o@[g as int]),
                        _ => true,
                    },
                decreases tab.tg.len() - bb,
            {
                proof { assert(tab_ok(m, pol, tp, i as nat, *tab)); }
                match &tab.tg[bb] {
                    Tgt::Call { cal: Some(j), tgt: _ } => { if *j < o.len() && o[*j] { s = true; } },
                    Tgt::Drop { d: Some(Some(g)), .. } => { if *g < o.len() && o[*g] { s = true; } },
                    _ => {},
                }
                bb += 1;
            }
            if s { o.set(i, true); ch = true; }
            proof {
                if !ch {
                    assert(tab_ok(m, pol, tp, i as nat, *tab));
                    assert(!src_fn(m, tp, i as nat)) by {
                        if src_fn(m, tp, i as nat) {
                            let l = choose|l: nat| src_node(m, tp, i as nat, l);
                            assert(l < tab.nloc && tab.sn@[l as int]);
                        }
                    }
                    assert forall|j: nat| j < m.insts@.len() && o@[j as int] implies !calls_to(m, i as nat, j) by {
                        if calls_to(m, i as nat, j) {
                            let b = inst_body(m, i as nat)->Some_0;
                            let x = choose|x: int| 0 <= x < b.blocks@.len() && match #[trigger] b.blocks@[x].terminator.kind {
                                TerminatorKind::Call { func, .. } => callee_of(m, func) matches Some((j2, _)) && j2 == j,
                                TerminatorKind::Drop { place, .. } => drop_target(m, b, place) == Some(Some(j)),
                                _ => false,
                            };
                            assert(tgt_ok(m, b, b.blocks@[x].terminator.kind, tab.tg@[x]));
                        }
                    }
                }
            }
        }
        i += 1;
    }
    ch
}

/// The reach over one dump: `orig`, then the nodes and `hit` bits, each to a pass that changes nothing.
pub fn taint_reach(m: &MirCrate, Ghost(pol): Ghost<Policy>, Ghost(tp): Ghost<TPol>, tabs: &Vec<FnTab>, off: &Vec<usize>)
    -> (r: Result<(Vec<bool>, Vec<bool>, Vec<bool>), Vec<u8>>)
    requires tabs_ok(*m, pol, tp, tabs@, off@, off@.last() as nat), off@.len() >= 1,
    ensures r matches Ok((t, o, h)) ==> t@.len() == off@.last() && h@.len() == tabs@.len() && o@.len() == tabs@.len()
        && t_closed(*m, pol, tp, tview(t@, off@), o@, h@),
{
    let n = tabs.len();
    let tl = off[n];
    let mut o: Vec<bool> = Vec::new();
    let mut h: Vec<bool> = Vec::new();
    let mut k: usize = 0;
    while k < n
        invariant k <= n, n == tabs@.len(), o@.len() == k, h@.len() == k,
        decreases n - k,
    {
        o.push(false);
        h.push(false);
        k += 1;
    }
    let mut t: Vec<bool> = Vec::new();
    let mut k: usize = 0;
    while k < tl
        invariant k <= tl, t@.len() == k,
        decreases tl - k,
    {
        t.push(false);
        k += 1;
    }
    let mut done = false;
    // `orig` only grows, so n changing passes and one quiet pass settle it.
    let mut left: usize = n;
    loop
        invariant_except_break !done,
        invariant o@.len() == n, n == tabs@.len(), tabs_ok(*m, pol, tp, tabs@, off@, tl as nat), done ==> orig_closed(*m, tp, o@),
        ensures o@.len() == n, done ==> orig_closed(*m, tp, o@),
        decreases left,
    {
        if !o_pass(Ghost(*m), Ghost(pol), Ghost(tp), tabs, Ghost(off@), Ghost(tl as nat), &mut o) { done = true; break; }
        if left == 0 { break; }
        left -= 1;
    }
    if !done { return Err(cat(b"taint: orig did not settle", b"")); }
    let limit = if n < usize::MAX - 2 && tl < usize::MAX - n - 2 { tl + n + 2 } else { usize::MAX };
    let mut done = false;
    let mut rounds: usize = 0;
    while !done && rounds < limit
        invariant o@.len() == n, h@.len() == n, n == tabs@.len(), t@.len() == tl, tabs_ok(*m, pol, tp, tabs@, off@, tl as nat),
            orig_closed(*m, tp, o@),
            done ==> (forall|i: nat, l: nat| #[trigger] src_node(*m, tp, i, l) ==> in_t(tview(t@, off@), i as int, l as int))
                && (forall|i: nat| i < m.insts@.len() && #[trigger] analysed(*m, pol, i) ==> fn_closed(*m, pol, tp, tview(t@, off@), o@, h@, i, inst_body(*m, i)->Some_0)),
        decreases limit - rounds,
    {
        match all_pass(m, Ghost(pol), Ghost(tp), tabs, off, &mut t, &o, &mut h) {
            Ok(ch) => { if !ch { done = true; } },
            Err(()) => return Err(cat(b"taint: a rule needs a local outside its fn's locals", b"")),
        }
        rounds += 1;
    }
    if !done { return Err(cat(b"taint: the reach did not settle", b"")); }
    proof { assert(tview(t@, off@).len() == m.insts@.len()); }
    Ok((t, o, h))
}

} // verus!
