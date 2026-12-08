//! The accept table's fixpoint (verified against `taint_acc::a_closed`), run after the kind tables' (`taint_kx`), which it
//! reads: passes over every analysed fn that holds a tainted local (no rule of another fn needs a bit, and no bit of it
//! counts, `lemma_a_fn_untainted`) until one changes nothing. What a read yields is an over-approximation of `krd_a`.
#[allow(unused_imports)]
use crate::look::*;
use crate::mir::*;
#[allow(unused_imports)]
use crate::policy::*;
#[cfg(verus_keep_ghost)]
use crate::sem::*;
#[allow(unused_imports)]
use crate::taint::*;
#[allow(unused_imports)]
use crate::taint_acc::*;
#[allow(unused_imports)]
use crate::taint_kind::*;
#[allow(unused_imports)]
use crate::taint_kx::*;
#[allow(unused_imports)]
use crate::taint_run::*;
#[allow(unused_imports)]
use crate::taint_x::*;
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ type tests (only implied)

pub fn x_bool_free(m: &MirCrate, t: Ty, fuel: usize) -> (r: bool)
    ensures r ==> bool_free(*m, t, fuel as nat),
    decreases fuel, 0nat,
{
    if fuel == 0 { return false; }
    let f = fuel - 1;
    let r = match x_rigid(m, t) { Some(r) => r, None => return false };
    match r {
        RigidTy::Char | RigidTy::Int(_) | RigidTy::Uint(_) | RigidTy::Float(_) | RigidTy::Str | RigidTy::Never
        | RigidTy::FnDef(_, _) | RigidTy::FnPtr(_) | RigidTy::RawPtr(_, _) | RigidTy::Ref(_, _, _) => true,
        RigidTy::Pat(e, _) | RigidTy::Array(e, _) | RigidTy::Slice(e) => x_bool_free(m, *e, f),
        RigidTy::Tuple(ts) => {
            let mut k: usize = 0;
            while k < ts.len()
                invariant k <= ts@.len(), f + 1 == fuel, forall|q: int| 0 <= q < k ==> bool_free(*m, #[trigger] ts@[q], f as nat),
                decreases ts.len() - k,
            {
                if !x_bool_free(m, ts[k], f) { return false; }
                k += 1;
            }
            true
        },
        RigidTy::Adt(_, _) => match x_adt_row(m, t) {
            Some(a) => (matches!(a.kind, AdtKind::Struct) || matches!(a.kind, AdtKind::Enum)) && x_fields_bf(m, a, f),
            None => false,
        },
        _ => false,
    }
}

fn x_fields_bf(m: &MirCrate, a: &Adt, f: usize) -> (r: bool)
    ensures r ==> forall|v: int, k: int| 0 <= v < a.variants@.len() && 0 <= k < a.variants@[v].fields@.len()
        ==> bool_free(*m, #[trigger] a.variants@[v].fields@[k], f as nat),
    decreases f, 1nat,
{
    let mut v: usize = 0;
    while v < a.variants.len()
        invariant v <= a.variants@.len(),
            forall|vv: int, q: int| 0 <= vv < v && 0 <= q < a.variants@[vv].fields@.len()
                ==> bool_free(*m, #[trigger] a.variants@[vv].fields@[q], f as nat),
        decreases a.variants.len() - v,
    {
        let fs = &a.variants[v].fields;
        let mut k: usize = 0;
        while k < fs.len()
            invariant k <= fs@.len(), v < a.variants@.len(), *fs == a.variants@[v as int].fields,
                forall|vv: int, q: int| 0 <= vv < v && 0 <= q < a.variants@[vv].fields@.len()
                    ==> bool_free(*m, #[trigger] a.variants@[vv].fields@[q], f as nat),
                forall|q: int| 0 <= q < k ==> bool_free(*m, #[trigger] fs@[q], f as nat),
            decreases fs.len() - k,
        {
            if !x_bool_free(m, fs[k], f) { return false; }
            k += 1;
        }
        v += 1;
    }
    true
}

/// `acc_ty` (only implied).
pub fn x_acc_ty(m: &MirCrate, t: Ty) -> (r: bool)
    ensures r ==> acc_ty(*m, t),
{
    match x_rigid(m, t) {
        Some(RigidTy::Tuple(ts)) => {
            let mut one = false;
            let mut k: usize = 0;
            while k < ts.len()
                invariant k <= ts@.len(), rigid(*m, t) == Some(RigidTy::Tuple(*ts)),
                    one ==> exists|q: int| 0 <= q < k && rigid(*m, #[trigger] ts@[q]) == Some(RigidTy::Bool),
                    forall|q: int| 0 <= q < k ==> rigid(*m, #[trigger] ts@[q]) == Some(RigidTy::Bool) || bool_free(*m, ts@[q], bfuel()),
                decreases ts.len() - k,
            {
                let b = matches!(x_rigid(m, ts[k]), Some(RigidTy::Bool));
                if !b && !x_bool_free(m, ts[k], 12) { return false; }
                if b { one = true; }
                k += 1;
            }
            one
        },
        _ => false,
    }
}

/// The `bool_free` memo, by type id (1 shown, 2 not shown, 0 not yet).
pub open spec fn bm_ok(m: MirCrate, bm: Seq<u8>) -> bool {
    forall|u: int| 0 <= u < bm.len() && bm[u] == 1u8 ==> bool_free(m, u as Ty, bfuel())
}

fn m_bfree(m: &MirCrate, t: Ty, bm: &mut Vec<u8>) -> (r: bool)
    requires bm_ok(*m, old(bm)@),
    ensures bm_ok(*m, final(bm)@), r ==> bool_free(*m, t, bfuel()),
{
    if t < bm.len() && bm[t] != 0 { return bm[t] == 1; }
    let r = x_bool_free(m, t, 12);
    if t < bm.len() { bm.set(t, if r { 1 } else { 2 }); }
    r
}

// ------------------------------------------------------------------ reads

/// The common premises of a read or a mark of the accept table in fn `i`.
pub open spec fn apre(t: Seq<bool>, off: Seq<usize>, x: KX, a: Seq<bool>, i: usize) -> bool { rpre(t, off, x, i) && a.len() == t.len() }

pub fn x_krd_a(m: &MirCrate, b: &Body, t: &Vec<bool>, kx: &KX, ax: &Vec<bool>, off: &Vec<usize>, i: usize, p: &Place, bm: &mut Vec<u8>) -> (r: bool)
    requires apre(t@, off@, *kx, ax@, i), bm_ok(*m, old(bm)@),
    ensures bm_ok(*m, final(bm)@), krd_a(*m, *b, tview(t@, off@), kview(*kx, off@), tview(ax@, off@), i as nat, *p) ==> r,
{
    let l = x_kld(t, kx, off, i, p);
    let y = p.local;
    match x_tplace_ty(m, b, p) {
        Some(u) => {
            if m_bfree(m, u, bm) { return false; }
            (if x_nd(&p.projection) == 0 { kbx(t, ax, off, i, y) } else { get(t, off, i, y) }) || l
        },
        None => get(t, off, i, y) || l,
    }
}

pub fn x_kop_a(m: &MirCrate, b: &Body, t: &Vec<bool>, kx: &KX, ax: &Vec<bool>, off: &Vec<usize>, i: usize, o: &Operand, bm: &mut Vec<u8>) -> (r: bool)
    requires apre(t@, off@, *kx, ax@, i), bm_ok(*m, old(bm)@),
    ensures bm_ok(*m, final(bm)@), kop_a(*m, *b, tview(t@, off@), kview(*kx, off@), tview(ax@, off@), i as nat, *o) ==> r,
{
    match o {
        Operand::Copy(p) | Operand::Move(p) => x_krd_a(m, b, t, kx, ax, off, i, p, bm),
        _ => false,
    }
}

fn x_kops_a(m: &MirCrate, b: &Body, t: &Vec<bool>, kx: &KX, ax: &Vec<bool>, off: &Vec<usize>, i: usize, os: &Vec<Operand>, bm: &mut Vec<u8>) -> (r: bool)
    requires apre(t@, off@, *kx, ax@, i), bm_ok(*m, old(bm)@),
    ensures bm_ok(*m, final(bm)@), kops_a(*m, *b, tview(t@, off@), kview(*kx, off@), tview(ax@, off@), i as nat, os@) ==> r,
{
    let ghost (tv, kv, av) = (tview(t@, off@), kview(*kx, off@), tview(ax@, off@));
    let mut k: usize = 0;
    while k < os.len()
        invariant k <= os@.len(), apre(t@, off@, *kx, ax@, i), bm_ok(*m, bm@), tv == tview(t@, off@), kv == kview(*kx, off@), av == tview(ax@, off@),
            forall|q: int| 0 <= q < k ==> !#[trigger] kop_a(*m, *b, tv, kv, av, i as nat, os@[q]),
        decreases os.len() - k,
    {
        if x_kop_a(m, b, t, kx, ax, off, i, &os[k], bm) { return true; }
        k += 1;
    }
    false
}

fn x_kmix_a(m: &MirCrate, tp: &TPol, b: &Body, t: &Vec<bool>, kx: &KX, ax: &Vec<bool>, off: &Vec<usize>, i: usize, o: &Operand,
    tm: &mut TyM, bm: &mut Vec<u8>) -> (r: bool)
    requires apre(t@, off@, *kx, ax@, i), tym_ok(*m, *old(tm)), bm_ok(*m, old(bm)@),
    ensures tym_ok(*m, *final(tm)), bm_ok(*m, final(bm)@),
        kmix_a(*m, *tp, *b, tview(t@, off@), kview(*kx, off@), tview(ax@, off@), i as nat, *o) ==> r,
{
    let x = x_kop(m, tp, b, t, kx, off, i, o, tm);
    x.0 || x.1 || x_kop_a(m, b, t, kx, ax, off, i, o, bm)
}

/// `arv` (only implied).
fn x_arv(m: &MirCrate, tp: &TPol, b: &Body, t: &Vec<bool>, kx: &KX, ax: &Vec<bool>, off: &Vec<usize>, i: usize, rv: &Rvalue, p: &Place,
    tm: &mut TyM, bm: &mut Vec<u8>) -> (r: bool)
    requires apre(t@, off@, *kx, ax@, i), tym_ok(*m, *old(tm)), bm_ok(*m, old(bm)@),
    ensures tym_ok(*m, *final(tm)), bm_ok(*m, final(bm)@),
        arv(*m, *tp, *b, tview(t@, off@), kview(*kx, off@), tview(ax@, off@), i as nat, *rv, *p) ==> r,
{
    match rv {
        Rvalue::Use(o, _) | Rvalue::Repeat(o, _) => x_kop_a(m, b, t, kx, ax, off, i, o, bm),
        Rvalue::CopyForDeref(q) => x_krd_a(m, b, t, kx, ax, off, i, q, bm),
        Rvalue::Cast(_, o, _) => x_kmix_a(m, tp, b, t, kx, ax, off, i, o, tm, bm),
        Rvalue::UnaryOp(op, o) => {
            if matches!(op, UnOp::PtrMetadata) {
                let mut v: Vec<usize> = Vec::new();
                x_op_idx(o, &mut v);
                proof { assert(nv(v@) =~= op_idx(*o)); }
                any_x(t, off, i, &v)
            } else {
                x_kmix_a(m, tp, b, t, kx, ax, off, i, o, tm, bm)
            }
        },
        Rvalue::BinaryOp(_, x, y) | Rvalue::CheckedBinaryOp(_, x, y) => {
            let a = x_kmix_a(m, tp, b, t, kx, ax, off, i, x, tm, bm);
            let c = x_kmix_a(m, tp, b, t, kx, ax, off, i, y, tm, bm);
            a || c
        },
        Rvalue::Aggregate(ak, os) => {
            let a = x_kops_a(m, b, t, kx, ax, off, i, os, bm);
            let x = x_kops(m, tp, b, t, kx, off, i, os, tm);
            a || (x_agg_pun(m, b, ak, p) && (x.0 || x.1))
        },
        Rvalue::Ref(_, _, q) | Rvalue::AddressOf(_, q) | Rvalue::Reborrow(_, _, q) => x_kld(t, kx, off, i, q),
        Rvalue::Discriminant(q) => x_kdisc(t, kx, off, i, q),
        Rvalue::Len(q) => x_idx_t(t, off, i, &q.projection),
        Rvalue::ThreadLocalRef(_) => false,
        Rvalue::Unknown(_) => true,
    }
}

// ------------------------------------------------------------------ marks

/// The marks' common ensures: the table keeps its length, and nothing changed unless `ch` was set.
pub open spec fn am_post(a: Seq<bool>, c: Seq<bool>, ch0: bool, ch1: bool) -> bool {
    &&& c.len() == a.len()
    &&& ch0 ==> ch1
    &&& !ch1 ==> c == a
}

/// `a_write` of `v` and kind bits `w` (over-approximating `sv` and `sw`) into place `p` of fn `i`.
fn x_awrite(m: &MirCrate, b: &Body, t: &Vec<bool>, kx: &KX, ax: &mut Vec<bool>, off: &Vec<usize>, i: usize, p: &Place,
    Ghost(sv): Ghost<bool>, v: bool, Ghost(sw): Ghost<KV>, w: (bool, bool, bool), ch: &mut bool) -> (r: Result<(), ()>)
    requires apre(t@, off@, *kx, old(ax)@, i), sv ==> v, kv_le(sw, w),
    ensures am_post(old(ax)@, final(ax)@, *old(ch), *final(ch)),
        r is Ok && !*final(ch) ==> a_write(*m, *b, tview(t@, off@), kview(*kx, off@), tview(final(ax)@, off@), i as nat, *p, sv, sw),
{
    if x_nd(&p.projection) == 0 && (v || ((w.0 || w.1 || w.2) && x_wpun(m, b, p)) || x_kld(t, kx, off, i, p)) { mk(t, ax, off, i, p.local, ch)?; }
    Ok(())
}

/// A borrow, into `z`, of its place's local's own storage.
fn x_aob(Ghost(m): Ghost<MirCrate>, Ghost(b): Ghost<Body>, fr: &Vec<bool>, t: &Vec<bool>, kx: &KX, ax: &mut Vec<bool>, off: &Vec<usize>,
    i: usize, rv: &Rvalue, z: usize, ch: &mut bool) -> (r: Result<(), ()>)
    requires apre(t@, off@, *kx, old(ax)@, i), forall|l: int| 0 <= l < fr@.len() && #[trigger] fr@[l] ==> lfree(m, b, l as nat),
    ensures am_post(old(ax)@, final(ax)@, *old(ch), *final(ch)),
        r is Ok && !*final(ch) ==> a_ob(m, b, tview(t@, off@), tview(final(ax)@, off@), i as nat, z as nat, *rv),
{
    match rv {
        Rvalue::Ref(_, _, q) | Rvalue::AddressOf(_, q) | Rvalue::Reborrow(_, _, q) => {
            proof { if (z as int) < fr@.len() && fr@[z as int] { assert(lfree(m, b, z as nat)); } }
            if !bit(fr, z) && x_nd(&q.projection) == 0 && get(t, off, i, z) { mk(t, ax, off, i, q.local, ch)?; }
            Ok(())
        },
        _ => Ok(()),
    }
}

/// The rule of one statement of fn `i`.
fn a_stmt_pass(m: &MirCrate, tp: &TPol, b: &Body, fr: &Vec<bool>, t: &Vec<bool>, kx: &KX, ax: &mut Vec<bool>, off: &Vec<usize>, i: usize,
    s: &Statement, tm: &mut TyM, bm: &mut Vec<u8>, ch: &mut bool) -> (r: Result<(), ()>)
    requires apre(t@, off@, *kx, old(ax)@, i), tym_ok(*m, *old(tm)), bm_ok(*m, old(bm)@),
        forall|l: int| 0 <= l < fr@.len() && #[trigger] fr@[l] ==> lfree(*m, *b, l as nat),
    ensures am_post(old(ax)@, final(ax)@, *old(ch), *final(ch)), tym_ok(*m, *final(tm)), bm_ok(*m, final(bm)@),
        r is Ok && !*final(ch) ==> a_stmt(*m, *tp, tview(t@, off@), kview(*kx, off@), tview(final(ax)@, off@), i as nat, *b, *s),
{
    match &s.kind {
        StatementKind::Assign(p, rv) => {
            let ghost a0 = ax@;
            let ghost sv = arv(*m, *tp, *b, tview(t@, off@), kview(*kx, off@), tview(ax@, off@), i as nat, *rv, *p);
            let ghost sw = krv(*m, *tp, *b, tview(t@, off@), kview(*kx, off@), i as nat, *rv, *p);
            let v = x_arv(m, tp, b, t, kx, ax, off, i, rv, p, tm, bm);
            let w = x_krv(m, tp, b, t, kx, off, i, rv, p, tm);
            x_awrite(m, b, t, kx, ax, off, i, p, Ghost(sv), v, Ghost(sw), w, ch)?;
            x_aob(Ghost(*m), Ghost(*b), fr, t, kx, ax, off, i, rv, p.local, ch)?;
            proof { if !*ch { assert(ax@ == a0); } }
            Ok(())
        },
        StatementKind::SetDiscriminant { place, variant_index: _ } =>
            x_awrite(m, b, t, kx, ax, off, i, place, Ghost(false), false, Ghost((false, false, false)), (false, false, false), ch),
        _ => Ok(()),
    }
}

/// The call rule at one call site of fn `i`.
#[allow(unused_variables)]
fn a_call_pass(m: &MirCrate, Ghost(pol): Ghost<Policy>, tp: &TPol, tabs: &Vec<FnTab>, off: &Vec<usize>, i: usize, b: &Body,
    func: &Operand, args: &Vec<Operand>, dest: &Place, cal: Option<usize>, tgt: Option<usize>, t: &Vec<bool>, o: &Vec<bool>,
    kx: &KX, ax: &mut Vec<bool>, bm: &mut Vec<u8>, ch: &mut bool) -> (r: Result<(), ()>)
    requires tabs_ok(*m, pol, *tp, tabs@, off@, t@.len()), i < tabs@.len(), o@.len() == tabs@.len(), apre(t@, off@, *kx, old(ax)@, i),
        bm_ok(*m, old(bm)@),
        match cal { Some(j) => callee_of(*m, *func) matches Some((j2, _)) && j2 == j as nat && j < tabs@.len(), None => callee_of(*m, *func) is None },
        on(tgt) == call_target(*m, *func, args@.len()), tgt matches Some(j) ==> j < tabs@.len(),
    ensures am_post(old(ax)@, final(ax)@, *old(ch), *final(ch)), bm_ok(*m, final(bm)@),
        r is Ok && !*final(ch) ==> a_call(*m, pol, *tp, tview(t@, off@), o@, kview(*kx, off@), tview(final(ax)@, off@), i as nat, *b, *func, args@, *dest),
{
    let ghost a0 = ax@;
    let ghost (tv, kv, av) = (tview(t@, off@), kview(*kx, off@), tview(ax@, off@));
    let (rc, _cin) = x_rc(Ghost(*m), Ghost(pol), Ghost(*tp), tabs, off, t, o, i, func, args, cal, tgt);
    let v = match tgt {
        Some(j) => {
            proof { assert(tab_ok(*m, pol, *tp, j as nat, tabs@[j as int])); }
            if tabs[j].fo { rc && kbx(t, ax, off, j, 0) } else if tabs[j].va { false } else { rc }
        },
        None => rc,
    };
    let ghost sv = aret(*m, pol, *tp, tv, o@, av, i as nat, *func, args@);
    let ghost sw = kret(*m, pol, *tp, tv, o@, kv, i as nat, *b, *func, args@);
    x_awrite(m, b, t, kx, ax, off, i, dest, Ghost(sv), v, Ghost(sw), (rc, rc, rc), ch)?;
    proof { if !*ch { assert(ax@ == a0); } }
    if let Some(j) = tgt {
        proof { assert(tab_ok(*m, pol, *tp, j as nat, tabs@[j as int])); }
        if tabs[j].has_body {
            let mut k: usize = 0;
            while k < args.len()
                invariant k <= args@.len(), apre(t@, off@, *kx, ax@, i), j + 1 < off@.len(), bm_ok(*m, bm@), tv == tview(t@, off@),
                    kv == kview(*kx, off@), ax@.len() == a0.len(), *old(ch) ==> *ch, !*ch ==> ax@ == a0, av == tview(a0, off@),
                    a0 == old(ax)@, !*ch ==> a_write(*m, *b, tv, kv, av, i as nat, *dest, sv, sw),
                    !*ch ==> forall|q: int| 0 <= q < k && #[trigger] kop_a(*m, *b, tv, kv, av, i as nat, args@[q])
                        ==> km(tv, tview(ax@, off@), j as nat, (q + 1) as nat),
                decreases args.len() - k,
            {
                if k >= usize::MAX - 1 { return Err(()); }
                let ghost ab = ax@;
                if x_kop_a(m, b, t, kx, ax, off, i, &args[k], bm) { mk(t, ax, off, j, k + 1, ch)?; }
                proof { if !*ch { assert(ax@ == ab); } }
                k += 1;
            }
        }
    }
    Ok(())
}

// ------------------------------------------------------------------ fns

/// One pass over fn `i`'s blocks.
fn a_fn_pass(m: &MirCrate, Ghost(pol): Ghost<Policy>, tp: &TPol, tabs: &Vec<FnTab>, off: &Vec<usize>, i: usize, b: &Body,
    t: &Vec<bool>, o: &Vec<bool>, kx: &KX, ax: &mut Vec<bool>, tm: &mut TyM, bm: &mut Vec<u8>, ch: &mut bool) -> (r: Result<(), ()>)
    requires tabs_ok(*m, pol, *tp, tabs@, off@, t@.len()), i < tabs@.len(), tabs@[i as int].analysed, inst_body(*m, i as nat) == Some(*b),
        o@.len() == tabs@.len(), apre(t@, off@, *kx, old(ax)@, i), tym_ok(*m, *old(tm)), bm_ok(*m, old(bm)@),
    ensures am_post(old(ax)@, final(ax)@, *old(ch), *final(ch)), tym_ok(*m, *final(tm)), bm_ok(*m, final(bm)@),
        r is Ok && !*final(ch) ==> a_fn(*m, pol, *tp, tview(t@, off@), o@, kview(*kx, off@), tview(final(ax)@, off@), i as nat, *b),
{
    let tab = &tabs[i];
    proof { assert(tab_ok(*m, pol, *tp, i as nat, *tab)); }
    let ghost a0 = ax@;
    let ghost (tv, kv) = (tview(t@, off@), kview(*kx, off@));
    let mut bb: usize = 0;
    while bb < b.blocks.len()
        invariant bb <= b.blocks@.len(), tabs_ok(*m, pol, *tp, tabs@, off@, t@.len()), i < tabs@.len(), *tab == tabs@[i as int],
            tab_ok(*m, pol, *tp, i as nat, *tab), inst_body(*m, i as nat) == Some(*b), o@.len() == tabs@.len(),
            apre(t@, off@, *kx, ax@, i), tym_ok(*m, *tm), bm_ok(*m, bm@), tv == tview(t@, off@), kv == kview(*kx, off@),
            ax@.len() == a0.len(), *old(ch) ==> *ch, !*ch ==> ax@ == a0, a0 == old(ax)@,
            !*ch ==> forall|x: int, k: int| 0 <= x < bb && 0 <= k < b.blocks@[x].statements@.len()
                ==> a_stmt(*m, *tp, tv, kv, tview(ax@, off@), i as nat, *b, #[trigger] b.blocks@[x].statements@[k]),
            !*ch ==> forall|x: int| 0 <= x < bb ==> a_term(*m, pol, *tp, tv, o@, kv, tview(ax@, off@), i as nat, *b, #[trigger] b.blocks@[x].terminator.kind),
        decreases b.blocks.len() - bb,
    {
        let ss = &b.blocks[bb].statements;
        let mut k: usize = 0;
        while k < ss.len()
            invariant k <= ss@.len(), bb < b.blocks@.len(), *ss == b.blocks@[bb as int].statements,
                tabs_ok(*m, pol, *tp, tabs@, off@, t@.len()), i < tabs@.len(), *tab == tabs@[i as int],
                tab_ok(*m, pol, *tp, i as nat, *tab), inst_body(*m, i as nat) == Some(*b), o@.len() == tabs@.len(),
                apre(t@, off@, *kx, ax@, i), tym_ok(*m, *tm), bm_ok(*m, bm@), tv == tview(t@, off@), kv == kview(*kx, off@),
                ax@.len() == a0.len(), *old(ch) ==> *ch, !*ch ==> ax@ == a0, a0 == old(ax)@,
                !*ch ==> forall|x: int, kk: int| 0 <= x < bb && 0 <= kk < b.blocks@[x].statements@.len()
                    ==> a_stmt(*m, *tp, tv, kv, tview(ax@, off@), i as nat, *b, #[trigger] b.blocks@[x].statements@[kk]),
                !*ch ==> forall|x: int| 0 <= x < bb ==> a_term(*m, pol, *tp, tv, o@, kv, tview(ax@, off@), i as nat, *b, #[trigger] b.blocks@[x].terminator.kind),
                !*ch ==> forall|q: int| 0 <= q < k ==> a_stmt(*m, *tp, tv, kv, tview(ax@, off@), i as nat, *b, #[trigger] ss@[q]),
            decreases ss.len() - k,
        {
            a_stmt_pass(m, tp, b, &tab.fr, t, kx, ax, off, i, &ss[k], tm, bm, ch)?;
            k += 1;
        }
        proof { assert(tgt_ok(*m, *b, b.blocks@[bb as int].terminator.kind, tab.tg@[bb as int])); }
        match &b.blocks[bb].terminator.kind {
            TerminatorKind::Call { func, args, destination, .. } => {
                let (cal, tgt) = match &tab.tg[bb] { Tgt::Call { cal, tgt } => (*cal, *tgt), _ => { proof { assert(false); } (None, None) } };
                a_call_pass(m, Ghost(pol), tp, tabs, off, i, b, func, args, destination, cal, tgt, t, o, kx, ax, bm, ch)?;
            },
            _ => {},
        }
        bb += 1;
    }
    Ok(())
}

/// Every source local of fn `i` takes the bit.
fn a_src_pass(Ghost(m): Ghost<MirCrate>, Ghost(pol): Ghost<Policy>, Ghost(tp): Ghost<TPol>, tabs: &Vec<FnTab>, off: &Vec<usize>, i: usize,
    t: &Vec<bool>, kx: &KX, ax: &mut Vec<bool>, ch: &mut bool) -> (r: Result<(), ()>)
    requires tabs_ok(m, pol, tp, tabs@, off@, t@.len()), i < tabs@.len(), apre(t@, off@, *kx, old(ax)@, i),
    ensures am_post(old(ax)@, final(ax)@, *old(ch), *final(ch)),
        r is Ok && !*final(ch) ==> forall|l: nat| #[trigger] src_node(m, tp, i as nat, l) ==> km(tview(t@, off@), tview(final(ax)@, off@), i as nat, l),
{
    let tab = &tabs[i];
    proof { assert(tab_ok(m, pol, tp, i as nat, *tab)); }
    let ghost a0 = ax@;
    let mut l: usize = 0;
    while l < tab.nloc
        invariant l <= tab.nloc, tabs_ok(m, pol, tp, tabs@, off@, t@.len()), i < tabs@.len(), *tab == tabs@[i as int], tab_ok(m, pol, tp, i as nat, *tab),
            apre(t@, off@, *kx, ax@, i), ax@.len() == a0.len(), *old(ch) ==> *ch, !*ch ==> ax@ == a0, a0 == old(ax)@,
            !*ch ==> forall|q: nat| q < l && #[trigger] src_node(m, tp, i as nat, q) ==> km(tview(t@, off@), tview(ax@, off@), i as nat, q),
        decreases tab.nloc - l,
    {
        if tab.sn[l] { mk(t, ax, off, i, l, ch)?; }
        l += 1;
    }
    Ok(())
}

/// A fn with no tainted local is closed, whatever the table: its rules' targets in it need no bit, and its rules into
/// other fns read only its tainted locals.
pub proof fn lemma_a_fn_untainted(m: MirCrate, pol: Policy, tp: TPol, t: Seq<Seq<bool>>, o: Seq<bool>, kt: KTabs, at: Seq<Seq<bool>>, i: nat, b: Body)
    requires forall|l: int| !#[trigger] in_t(t, i as int, l),
    ensures a_fn(m, pol, tp, t, o, kt, at, i, b),
{
    assert forall|bb: int| 0 <= bb < b.blocks@.len() implies a_term(m, pol, tp, t, o, kt, at, i, b, #[trigger] b.blocks@[bb].terminator.kind) by {
        match b.blocks@[bb].terminator.kind {
            TerminatorKind::Call { func, args, .. } => {
                assert forall|k: int| 0 <= k < args@.len() implies !#[trigger] kop_a(m, b, t, kt, at, i, args@[k]) by {
                    match args@[k] {
                        Operand::Copy(p) => lemma_krd_a_t(m, b, t, kt, at, i, p),
                        Operand::Move(p) => lemma_krd_a_t(m, b, t, kt, at, i, p),
                        _ => {},
                    }
                }
            },
            _ => {},
        }
    }
}

/// The accept table over one dump: passes over every analysed fn holding a tainted local, and every fn's sources, until
/// one changes nothing.
pub fn acc_reach(m: &MirCrate, Ghost(pol): Ghost<Policy>, tp: &TPol, tabs: &Vec<FnTab>, off: &Vec<usize>, t: &Vec<bool>, o: &Vec<bool>, kx: &KX)
    -> (r: Result<Vec<bool>, Vec<u8>>)
    requires tabs_ok(*m, pol, *tp, tabs@, off@, t@.len()), o@.len() == tabs@.len(), kx_ok(t@, off@, *kx),
    ensures r matches Ok(ax) ==> ax@.len() == t@.len() && a_closed(*m, pol, *tp, tview(t@, off@), o@, kview(*kx, off@), tview(ax@, off@)),
{
    let n = tabs.len();
    let tl = t.len();
    let mut ax: Vec<bool> = Vec::new();
    while ax.len() < tl
        invariant ax@.len() <= tl, tl == t@.len(),
        decreases tl - ax.len(),
    {
        ax.push(false);
    }
    let mut tm = tym_new(m);
    let mut bm: Vec<u8> = Vec::new();
    while bm.len() < m.tys.len()
        invariant forall|u: int| 0 <= u < bm@.len() ==> bm@[u] == 0u8,
        decreases m.tys.len() - bm.len(),
    {
        bm.push(0);
    }
    let ghost (tv, kv) = (tview(t@, off@), kview(*kx, off@));
    // every changing round sets a bit
    let limit = if tl < usize::MAX - 2 { tl + 2 } else { usize::MAX };
    let mut done = false;
    let mut rounds: usize = 0;
    while !done && rounds < limit
        invariant n == tabs@.len(), tabs_ok(*m, pol, *tp, tabs@, off@, t@.len()), o@.len() == tabs@.len(), kx_ok(t@, off@, *kx),
            ax@.len() == t@.len(), tym_ok(*m, tm), bm_ok(*m, bm@), tv == tview(t@, off@), kv == kview(*kx, off@),
            done ==> a_closed(*m, pol, *tp, tv, o@, kv, tview(ax@, off@)),
        decreases limit - rounds,
    {
        let mut ch = false;
        let mut i: usize = 0;
        while i < n
            invariant i <= n, n == tabs@.len(), tabs_ok(*m, pol, *tp, tabs@, off@, t@.len()), o@.len() == tabs@.len(), kx_ok(t@, off@, *kx),
                ax@.len() == t@.len(), tym_ok(*m, tm), bm_ok(*m, bm@), tv == tview(t@, off@), kv == kview(*kx, off@),
                !ch ==> forall|ii: nat, l: nat| ii < i && #[trigger] src_node(*m, *tp, ii, l) ==> km(tv, tview(ax@, off@), ii, l),
                !ch ==> forall|ii: nat| ii < i && #[trigger] analysed(*m, pol, ii) ==> a_fn(*m, pol, *tp, tv, o@, kv, tview(ax@, off@), ii, inst_body(*m, ii)->Some_0),
            decreases n - i,
        {
            proof { assert(tab_ok(*m, pol, *tp, i as nat, tabs@[i as int])); assert(off@.len() == tabs@.len() + 1); }
            if a_src_pass(Ghost(*m), Ghost(pol), Ghost(*tp), tabs, off, i, t, kx, &mut ax, &mut ch).is_err() {
                return Err(crate::pipeline::cat(b"taint: an accept rule needs a local outside its fn's locals", b""));
            }
            if tabs[i].analysed {
                let b = match x_inst_body(m, i) { Some(b) => b, None => { proof { assert(false); } return Err(Vec::new()); } };
                if crate::taint_vd::any_node(t, off, i) {
                    if a_fn_pass(m, Ghost(pol), tp, tabs, off, i, b, t, o, kx, &mut ax, &mut tm, &mut bm, &mut ch).is_err() {
                        return Err(crate::pipeline::cat(b"taint: an accept rule needs a local outside its fn's locals", b""));
                    }
                } else {
                    proof { lemma_a_fn_untainted(*m, pol, *tp, tv, o@, kv, tview(ax@, off@), i as nat, *b); }
                }
            }
            i += 1;
        }
        if !ch {
            done = true;
            proof {
                assert forall|ii: nat| ii < m.insts@.len() && #[trigger] analysed(*m, pol, ii)
                    implies a_fn(*m, pol, *tp, tv, o@, kv, tview(ax@, off@), ii, inst_body(*m, ii)->Some_0) by { assert(ii < n); }
                assert forall|ii: nat, l: nat| #[trigger] src_node(*m, *tp, ii, l) implies km(tv, tview(ax@, off@), ii, l) by {
                    assert(ii < m.insts@.len());
                }
            }
        }
        rounds += 1;
    }
    if !done { return Err(crate::pipeline::cat(b"taint: the accept table did not settle", b"")); }
    Ok(ax)
}

} // verus!
