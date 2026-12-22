//! The kind tables' fixpoint (verified against `taint_kind::k_closed`): passes over every analysed fn that holds a
//! tainted local (no rule of another fn needs a bit, and no bit of it counts, `lemma_k_fn_untainted`) until one changes
//! nothing. What a read yields is computed as an over-approximation of `krd` (the type tests only implied).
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
use crate::taint_kind::*;
use crate::taint_len::{x_len_place, x_op_base, x_op_proj, x_rv_bases, x_rv_proj};
#[cfg(verus_keep_ghost)]
use crate::taint_org::{ptr_free, pfuel};
use crate::taint_org::x_ptr_free;
#[allow(unused_imports)]
use crate::taint_run::*;
#[allow(unused_imports)]
use crate::taint_x::*;
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ type tests (only implied)

pub fn x_fieldless(m: &MirCrate, t: Ty) -> (r: bool)
    ensures r ==> fieldless(*m, t),
{
    match x_adt_row(m, t) {
        Some(a) => {
            if !matches!(a.kind, AdtKind::Struct) { return false; }
            let mut v: usize = 0;
            while v < a.variants.len()
                invariant v <= a.variants@.len(), forall|q: int| 0 <= q < v ==> (#[trigger] a.variants@[q]).fields@.len() == 0,
                decreases a.variants.len() - v,
            {
                if a.variants[v].fields.len() != 0 { return false; }
                v += 1;
            }
            true
        },
        None => false,
    }
}

pub fn x_addr_ty(m: &MirCrate, t: Ty, fuel: usize) -> (r: bool)
    ensures r ==> addr_ty(*m, t, fuel as nat),
    decreases fuel,
{
    match x_rigid(m, t) {
        Some(RigidTy::RawPtr(_, _)) | Some(RigidTy::Ref(_, _, _)) => true,
        Some(RigidTy::Pat(base, _)) => fuel > 0 && x_addr_ty(m, *base, fuel - 1),
        Some(RigidTy::Adt(_, _)) => {
            if fuel == 0 { return false; }
            match x_adt_row(m, t) {
                Some(a) => {
                    if !matches!(a.kind, AdtKind::Struct) || a.variants.len() != 1 || a.variants[0].fields.len() == 0 { return false; }
                    let fs = &a.variants[0].fields;
                    if !x_addr_ty(m, fs[0], fuel - 1) { return false; }
                    let mut q: usize = 1;
                    while q < fs.len()
                        invariant 1 <= q <= fs@.len(), *fs == a.variants@[0].fields, forall|z: int| 1 <= z < q ==> fieldless(*m, #[trigger] fs@[z]),
                        decreases fs.len() - q,
                    {
                        if !x_fieldless(m, fs[q]) { return false; }
                        q += 1;
                    }
                    true
                },
                None => false,
            }
        },
        _ => false,
    }
}

fn x_args_ef(m: &MirCrate, gs: &Vec<GenericArgKind>, f: usize) -> (r: bool)
    ensures r ==> forall|k: int| 0 <= k < gs@.len() ==> match #[trigger] gs@[k] {
        GenericArgKind::Type(u) => enum_free(*m, u, f as nat),
        GenericArgKind::Unknown(_) => false,
        _ => true,
    },
    decreases f, 1nat,
{
    let mut k: usize = 0;
    while k < gs.len()
        invariant k <= gs@.len(), forall|q: int| 0 <= q < k ==> match #[trigger] gs@[q] {
            GenericArgKind::Type(u) => enum_free(*m, u, f as nat),
            GenericArgKind::Unknown(_) => false,
            _ => true,
        },
        decreases gs.len() - k,
    {
        match &gs[k] {
            GenericArgKind::Type(u) => { if !x_enum_free(m, *u, f) { return false; } },
            GenericArgKind::Unknown(_) => { return false; },
            _ => {},
        }
        k += 1;
    }
    true
}

fn x_fields_ef(m: &MirCrate, a: &Adt, f: usize) -> (r: bool)
    ensures r ==> forall|v: int, k: int| 0 <= v < a.variants@.len() && 0 <= k < a.variants@[v].fields@.len()
        ==> enum_free(*m, #[trigger] a.variants@[v].fields@[k], f as nat),
    decreases f, 1nat,
{
    let mut v: usize = 0;
    while v < a.variants.len()
        invariant v <= a.variants@.len(),
            forall|vv: int, q: int| 0 <= vv < v && 0 <= q < a.variants@[vv].fields@.len()
                ==> enum_free(*m, #[trigger] a.variants@[vv].fields@[q], f as nat),
        decreases a.variants.len() - v,
    {
        let fs = &a.variants[v].fields;
        let mut k: usize = 0;
        while k < fs.len()
            invariant k <= fs@.len(), v < a.variants@.len(), *fs == a.variants@[v as int].fields,
                forall|vv: int, q: int| 0 <= vv < v && 0 <= q < a.variants@[vv].fields@.len()
                    ==> enum_free(*m, #[trigger] a.variants@[vv].fields@[q], f as nat),
                forall|q: int| 0 <= q < k ==> enum_free(*m, #[trigger] fs@[q], f as nat),
            decreases fs.len() - k,
        {
            if !x_enum_free(m, fs[k], f) { return false; }
            k += 1;
        }
        v += 1;
    }
    true
}

pub fn x_enum_free(m: &MirCrate, t: Ty, fuel: usize) -> (r: bool)
    ensures r ==> enum_free(*m, t, fuel as nat),
    decreases fuel, 0nat,
{
    if fuel == 0 { return false; }
    let f = fuel - 1;
    let r = match x_rigid(m, t) { Some(r) => r, None => return false };
    match r {
        RigidTy::Bool | RigidTy::Char | RigidTy::Int(_) | RigidTy::Uint(_) | RigidTy::Float(_) | RigidTy::Str | RigidTy::Never
        | RigidTy::FnDef(_, _) | RigidTy::FnPtr(_) => true,
        RigidTy::Pat(e, _) | RigidTy::Array(e, _) | RigidTy::Slice(e) | RigidTy::RawPtr(e, _) | RigidTy::Ref(_, e, _) => x_enum_free(m, *e, f),
        RigidTy::Tuple(ts) => {
            let mut k: usize = 0;
            while k < ts.len()
                invariant k <= ts@.len(), f + 1 == fuel, forall|q: int| 0 <= q < k ==> enum_free(*m, #[trigger] ts@[q], f as nat),
                decreases ts.len() - k,
            {
                if !x_enum_free(m, ts[k], f) { return false; }
                k += 1;
            }
            true
        },
        RigidTy::Adt(_, args) => match x_adt_row(m, t) {
            Some(a) => matches!(a.kind, AdtKind::Struct) && x_fields_ef(m, a, f) && x_args_ef(m, &args.0, f),
            None => false,
        },
        _ => false,
    }
}

fn x_fields_thin(m: &MirCrate, a: &Adt, f: usize) -> (r: bool)
    ensures r ==> forall|v: int, k: int| 0 <= v < a.variants@.len() && 0 <= k < a.variants@[v].fields@.len()
        ==> thin(*m, #[trigger] a.variants@[v].fields@[k], f as nat),
    decreases f, 1nat,
{
    let mut v: usize = 0;
    while v < a.variants.len()
        invariant v <= a.variants@.len(),
            forall|vv: int, q: int| 0 <= vv < v && 0 <= q < a.variants@[vv].fields@.len()
                ==> thin(*m, #[trigger] a.variants@[vv].fields@[q], f as nat),
        decreases a.variants.len() - v,
    {
        let fs = &a.variants[v].fields;
        let mut k: usize = 0;
        while k < fs.len()
            invariant k <= fs@.len(), v < a.variants@.len(), *fs == a.variants@[v as int].fields,
                forall|vv: int, q: int| 0 <= vv < v && 0 <= q < a.variants@[vv].fields@.len()
                    ==> thin(*m, #[trigger] a.variants@[vv].fields@[q], f as nat),
                forall|q: int| 0 <= q < k ==> thin(*m, #[trigger] fs@[q], f as nat),
            decreases fs.len() - k,
        {
            if !x_thin(m, fs[k], f) { return false; }
            k += 1;
        }
        v += 1;
    }
    true
}

pub fn x_thin(m: &MirCrate, t: Ty, fuel: usize) -> (r: bool)
    ensures r ==> thin(*m, t, fuel as nat),
    decreases fuel, 0nat,
{
    if fuel == 0 { return false; }
    let f = fuel - 1;
    let r = match x_rigid(m, t) { Some(r) => r, None => return false };
    match r {
        RigidTy::Bool | RigidTy::Char | RigidTy::Int(_) | RigidTy::Uint(_) | RigidTy::Float(_) | RigidTy::Str | RigidTy::Never
        | RigidTy::FnDef(_, _) | RigidTy::FnPtr(_) => true,
        RigidTy::RawPtr(e, _) | RigidTy::Ref(_, e, _) => matches!(x_rigid(m, *e), Some(RigidTy::Str)) || x_ptr_free(m, *e, 8),
        RigidTy::Pat(e, _) | RigidTy::Array(e, _) | RigidTy::Slice(e) => x_thin(m, *e, f),
        RigidTy::Tuple(ts) => {
            let mut k: usize = 0;
            while k < ts.len()
                invariant k <= ts@.len(), f + 1 == fuel, forall|q: int| 0 <= q < k ==> thin(*m, #[trigger] ts@[q], f as nat),
                decreases ts.len() - k,
            {
                if !x_thin(m, ts[k], f) { return false; }
                k += 1;
            }
            true
        },
        RigidTy::Adt(_, _) => match x_adt_row(m, t) {
            Some(a) => (matches!(a.kind, AdtKind::Struct) || matches!(a.kind, AdtKind::Enum)) && x_fields_thin(m, a, f),
            None => false,
        },
        _ => false,
    }
}

/// The type tests' memo, by type id (1 shown, 2 not shown, 0 not yet).
pub struct TyM {
    pub a: Vec<u8>,
    pub p: Vec<u8>,
    pub e: Vec<u8>,
    pub d: Vec<u8>,
}

pub open spec fn tym_ok(m: MirCrate, x: TyM) -> bool {
    &&& forall|u: int| 0 <= u < x.a@.len() && x.a@[u] == 1u8 ==> addr_ty(m, u as Ty, afuel())
    &&& forall|u: int| 0 <= u < x.p@.len() && x.p@[u] == 1u8 ==> ptr_free(m, u as Ty, pfuel())
    &&& forall|u: int| 0 <= u < x.e@.len() && x.e@[u] == 1u8 ==> enum_free(m, u as Ty, efuel())
    &&& forall|u: int| 0 <= u < x.d@.len() && x.d@[u] == 1u8 ==> thin(m, u as Ty, thfuel())
}

fn zeros(n: usize) -> (r: Vec<u8>)
    ensures r@.len() == n, forall|u: int| 0 <= u < n ==> r@[u] == 0u8,
{
    let mut r: Vec<u8> = Vec::new();
    while r.len() < n
        invariant r@.len() <= n, forall|u: int| 0 <= u < r@.len() ==> r@[u] == 0u8,
        decreases n - r.len(),
    {
        r.push(0);
    }
    r
}

pub fn tym_new(m: &MirCrate) -> (r: TyM)
    ensures tym_ok(*m, r),
{
    let n = m.tys.len();
    TyM { a: zeros(n), p: zeros(n), e: zeros(n), d: zeros(n) }
}

fn m_addr(m: &MirCrate, t: Ty, x: &mut TyM) -> (r: bool)
    requires tym_ok(*m, *old(x)),
    ensures tym_ok(*m, *final(x)), r ==> addr_ty(*m, t, afuel()),
{
    if t < x.a.len() && x.a[t] != 0 { return x.a[t] == 1; }
    let r = x_addr_ty(m, t, 6);
    if t < x.a.len() { x.a.set(t, if r { 1 } else { 2 }); }
    r
}

fn m_pfree(m: &MirCrate, t: Ty, x: &mut TyM) -> (r: bool)
    requires tym_ok(*m, *old(x)),
    ensures tym_ok(*m, *final(x)), r ==> ptr_free(*m, t, pfuel()),
{
    if t < x.p.len() && x.p[t] != 0 { return x.p[t] == 1; }
    let r = x_ptr_free(m, t, 8);
    if t < x.p.len() { x.p.set(t, if r { 1 } else { 2 }); }
    r
}

fn m_efree(m: &MirCrate, t: Ty, x: &mut TyM) -> (r: bool)
    requires tym_ok(*m, *old(x)),
    ensures tym_ok(*m, *final(x)), r ==> enum_free(*m, t, efuel()),
{
    if t < x.e.len() && x.e[t] != 0 { return x.e[t] == 1; }
    let r = x_enum_free(m, t, 12);
    if t < x.e.len() { x.e.set(t, if r { 1 } else { 2 }); }
    r
}

fn m_thin(m: &MirCrate, t: Ty, x: &mut TyM) -> (r: bool)
    requires tym_ok(*m, *old(x)),
    ensures tym_ok(*m, *final(x)), r ==> thin(*m, t, thfuel()),
{
    if t < x.d.len() && x.d[t] != 0 { return x.d[t] == 1; }
    let r = x_thin(m, t, 8);
    if t < x.d.len() { x.d.set(t, if r { 1 } else { 2 }); }
    r
}

// ------------------------------------------------------------------ the tables and reads

/// A value's bits (`KV`), over-approximated.
pub type XV = (bool, bool, bool, bool, bool);

/// The kind tables, flat as `t` (cut at the same offsets).
pub struct KX {
    pub o: Vec<bool>,
    pub p: Vec<bool>,
    pub k: Vec<bool>,
    pub p1: Vec<bool>,
    pub p2: Vec<bool>,
    pub q: Vec<bool>,
    pub q1: Vec<bool>,
    pub q2: Vec<bool>,
}

pub open spec fn kview(x: KX, off: Seq<usize>) -> KTabs {
    KTabs { o: tview(x.o@, off), p: tview(x.p@, off), k: tview(x.k@, off), p1: tview(x.p1@, off), p2: tview(x.p2@, off),
        q: tview(x.q@, off), q1: tview(x.q1@, off), q2: tview(x.q2@, off) }
}

/// The tables seen from the other context (`sw`).
fn x_sw(x: KX) -> (r: KX)
    ensures forall|off: Seq<usize>| #[trigger] kview(r, off) == sw(kview(x, off)), r.o == x.o, r.k == x.k, r.p == x.q, r.p1 == x.q1, r.p2 == x.q2,
        r.q == x.p, r.q1 == x.p1, r.q2 == x.p2,
{
    KX { o: x.o, p: x.q, k: x.k, p1: x.q1, p2: x.q2, q: x.p, q1: x.p1, q2: x.p2 }
}

/// `off` cuts `t` and the tables, which have `t`'s length.
pub open spec fn kx_ok(t: Seq<bool>, off: Seq<usize>, x: KX) -> bool {
    &&& off.len() >= 1 && offs_ok(off, (off.len() - 1) as nat, t.len())
    &&& x.o@.len() == t.len() && x.p@.len() == t.len() && x.k@.len() == t.len() && x.p1@.len() == t.len()
        && x.p2@.len() == t.len() && x.q@.len() == t.len() && x.q1@.len() == t.len() && x.q2@.len() == t.len()
}

/// The common premises of a read or a mark in fn `i`.
pub open spec fn rpre(t: Seq<bool>, off: Seq<usize>, x: KX, i: usize) -> bool { kx_ok(t, off, x) && i + 1 < off.len() }

pub open spec fn kxe(a: KX, c: KX) -> bool {
    a.o@ == c.o@ && a.p@ == c.p@ && a.k@ == c.k@ && a.p1@ == c.p1@ && a.p2@ == c.p2@ && a.q@ == c.q@ && a.q1@ == c.q1@ && a.q2@ == c.q2@
}

/// What a read yields, over-approximated: each spec bit implies the exec one.
pub open spec fn kv_le(s: KV, r: XV) -> bool {
    (s.0 ==> r.0) && (s.1 ==> r.1) && (s.2 ==> r.2) && (s.3 ==> r.3) && (s.4 ==> r.4)
}

pub fn xall(v: bool) -> (r: XV)
    ensures r == kall(v),
{
    (v, v, v, v, v)
}

pub fn xany(v: XV) -> (r: bool)
    ensures r == kany(v),
{
    v.0 || v.1 || v.2 || v.3 || v.4
}

pub fn x_nd(ps: &Vec<ProjectionElem>) -> (r: usize)
    ensures r as nat == nd(ps@),
{
    let mut n: usize = 0;
    let mut k: usize = 0;
    while k < ps.len()
        invariant k <= ps@.len(), n <= k, n as nat == nd(ps@.subrange(0, k as int)),
        decreases ps.len() - k,
    {
        proof { assert(ps@.subrange(0, k + 1).drop_last() =~= ps@.subrange(0, k as int)); }
        if matches!(ps[k], ProjectionElem::Deref) { n += 1; }
        k += 1;
    }
    proof { assert(ps@.subrange(0, ps@.len() as int) =~= ps@); }
    n
}

/// Whether node `(i, l)` is tainted and has bit `x`.
pub fn kbx(t: &Vec<bool>, x: &Vec<bool>, off: &Vec<usize>, i: usize, l: usize) -> (r: bool)
    requires i + 1 < off@.len(), offs_ok(off@, (off@.len() - 1) as nat, t@.len()), x@.len() == t@.len(),
    ensures r == kb(tview(t@, off@), tview(x@, off@), i as nat, l as nat),
{
    get(t, off, i, l) && get(x, off, i, l)
}

pub fn x_op_t(t: &Vec<bool>, off: &Vec<usize>, i: usize, o: &Operand) -> (r: bool)
    requires i + 1 < off@.len(), offs_ok(off@, (off@.len() - 1) as nat, t@.len()),
    ensures r == any_t(tview(t@, off@), i as nat, op_locals(*o)),
{
    let mut v: Vec<usize> = Vec::new();
    x_op_locals(o, &mut v);
    proof { assert(nv(v@) =~= op_locals(*o)); }
    any_x(t, off, i, &v)
}

pub fn x_idx_t(t: &Vec<bool>, off: &Vec<usize>, i: usize, ps: &Vec<ProjectionElem>) -> (r: bool)
    requires i + 1 < off@.len(), offs_ok(off@, (off@.len() - 1) as nat, t@.len()),
    ensures r == any_t(tview(t@, off@), i as nat, idx_locals(ps@)),
{
    let mut v: Vec<usize> = Vec::new();
    x_idx_locals(ps, &mut v);
    proof { assert(nv(v@) =~= idx_locals(ps@)); }
    any_x(t, off, i, &v)
}

/// `kl` (exact).
pub fn x_kl(t: &Vec<bool>, kx: &KX, off: &Vec<usize>, i: usize, y: usize, n: usize) -> (r: bool)
    requires rpre(t@, off@, *kx, i),
    ensures r == kl(tview(t@, off@), kview(*kx, off@), i as nat, y as nat, n as nat),
{
    if n == 0 { kbx(t, &kx.p, off, i, y) } else if n == 1 { kbx(t, &kx.p1, off, i, y) } else { kbx(t, &kx.p2, off, i, y) }
}

/// `kl` at `n + 1` (exact).
fn x_kl1(t: &Vec<bool>, kx: &KX, off: &Vec<usize>, i: usize, y: usize, n: usize) -> (r: bool)
    requires rpre(t@, off@, *kx, i),
    ensures r == kl(tview(t@, off@), kview(*kx, off@), i as nat, y as nat, n as nat + 1),
{
    x_kl(t, kx, off, i, y, if n == 0 { 1 } else { 2 })
}

/// `klu` at `n + 1` (exact).
fn x_klu1(t: &Vec<bool>, kx: &KX, off: &Vec<usize>, i: usize, y: usize, n: usize) -> (r: bool)
    requires rpre(t@, off@, *kx, i),
    ensures r == klu(tview(t@, off@), kview(*kx, off@), i as nat, y as nat, n as nat + 1),
{
    x_kl1(t, kx, off, i, y, n) || x_kl(t, kx, off, i, y, 2)
}

pub fn x_kld(t: &Vec<bool>, kx: &KX, off: &Vec<usize>, i: usize, p: &Place) -> (r: bool)
    requires rpre(t@, off@, *kx, i),
    ensures kld(tview(t@, off@), kview(*kx, off@), i as nat, *p) ==> r,
{
    let n = x_nd(&p.projection);
    (n >= 1 && x_kl(t, kx, off, i, p.local, 0)) || (n >= 2 && x_kl(t, kx, off, i, p.local, 1)) || (n >= 3 && x_kl(t, kx, off, i, p.local, 2))
        || x_idx_t(t, off, i, &p.projection)
}

fn x_krd(m: &MirCrate, tp: &TPol, b: &Body, t: &Vec<bool>, kx: &KX, off: &Vec<usize>, i: usize, p: &Place, tm: &mut TyM)
    -> (r: XV)
    requires rpre(t@, off@, *kx, i), tym_ok(*m, *old(tm)),
    ensures tym_ok(*m, *final(tm)), kv_le(krd(*m, *tp, *b, tview(t@, off@), kview(*kx, off@), i as nat, *p), r),
{
    let ix = x_idx_t(t, off, i, &p.projection);
    if x_len_place(m, tp, b, p) { return xall(ix); }
    let l = x_kld(t, kx, off, i, p);
    let n = x_nd(&p.projection);
    let o0 = n == 0;
    let y = p.local;
    let ty = get(t, off, i, y);
    match x_tplace_ty(m, b, p) {
        Some(u) => {
            let a = m_addr(m, u, tm);
            let pf = m_pfree(m, u, tm);
            let ef = m_efree(m, u, tm);
            let ob = if o0 { kbx(t, &kx.o, off, i, y) } else { ty };
            (!a && (ob || l), !pf && (x_kl(t, kx, off, i, y, n) || l), !ef && (kbx(t, &kx.k, off, i, y) || l),
                !pf && (x_kl1(t, kx, off, i, y, n) || l), !pf && (x_kl(t, kx, off, i, y, 2) || l))
        },
        None => {
            xall(ty || l)
        },
    }
}

pub fn x_kop(m: &MirCrate, tp: &TPol, b: &Body, t: &Vec<bool>, kx: &KX, off: &Vec<usize>, i: usize, o: &Operand, tm: &mut TyM)
    -> (r: XV)
    requires rpre(t@, off@, *kx, i), tym_ok(*m, *old(tm)),
    ensures tym_ok(*m, *final(tm)), kv_le(kop(*m, *tp, *b, tview(t@, off@), kview(*kx, off@), i as nat, *o), r),
{
    match o {
        Operand::Copy(p) | Operand::Move(p) => x_krd(m, tp, b, t, kx, off, i, p, tm),
        _ => xall(false),
    }
}

pub fn x_kops(m: &MirCrate, tp: &TPol, b: &Body, t: &Vec<bool>, kx: &KX, off: &Vec<usize>, i: usize, os: &Vec<Operand>, tm: &mut TyM)
    -> (r: XV)
    requires rpre(t@, off@, *kx, i), tym_ok(*m, *old(tm)),
    ensures tym_ok(*m, *final(tm)), kv_le(kops(*m, *tp, *b, tview(t@, off@), kview(*kx, off@), i as nat, os@), r),
{
    let ghost tv = tview(t@, off@);
    let ghost kv = kview(*kx, off@);
    let mut r = xall(false);
    let mut k: usize = 0;
    while k < os.len()
        invariant k <= os@.len(), rpre(t@, off@, *kx, i), tym_ok(*m, *tm), tv == tview(t@, off@), kv == kview(*kx, off@),
            forall|q: int| 0 <= q < k ==> kv_le(#[trigger] kop(*m, *tp, *b, tv, kv, i as nat, os@[q]), r),
        decreases os.len() - k,
    {
        let x = x_kop(m, tp, b, t, kx, off, i, &os[k], tm);
        r = (r.0 || x.0, r.1 || x.1, r.2 || x.2, r.3 || x.3, r.4 || x.4);
        k += 1;
    }
    r
}

pub fn x_pun(m: &MirCrate, b: &Body, o: &Operand, ty: Ty, tm: &mut TyM) -> (r: bool)
    requires tym_ok(*m, *old(tm)),
    ensures tym_ok(*m, *final(tm)), pun(*m, *b, *o, ty) ==> r,
{
    if !m_efree(m, ty, tm) { return true; }
    match crate::taint_flow::x_op_ty(m, b, o) { Some(s) => !m_efree(m, s, tm), None => true }
}

fn x_apun(m: &MirCrate, b: &Body, o: &Operand, ty: Ty, tm: &mut TyM) -> (r: bool)
    requires tym_ok(*m, *old(tm)),
    ensures tym_ok(*m, *final(tm)), apun(*m, *b, *o, ty) ==> r,
{
    if !m_thin(m, ty, tm) { return true; }
    match crate::taint_flow::x_op_ty(m, b, o) { Some(s) => !m_thin(m, s, tm), None => true }
}

fn x_agg_apun(m: &MirCrate, b: &Body, ak: &AggregateKind, p: &Place, tm: &mut TyM) -> (r: bool)
    requires tym_ok(*m, *old(tm)),
    ensures tym_ok(*m, *final(tm)), agg_apun(*m, *b, *ak, *p) ==> r,
{
    if !x_agg_pun(m, b, ak, p) { return false; }
    if !matches!(ak, AggregateKind::RawPtr(_, _)) { return true; }
    match x_tplace_ty(m, b, p) { Some(u) => !m_thin(m, u, tm), None => true }
}

pub fn x_agg_pun(m: &MirCrate, b: &Body, ak: &AggregateKind, p: &Place) -> (r: bool)
    ensures r == agg_pun(*m, *b, *ak, *p),
{
    if matches!(ak, AggregateKind::RawPtr(_, _)) { return true; }
    match x_tplace_ty(m, b, p) {
        Some(u) => match x_rigid(m, u) {
            Some(RigidTy::Adt(_, _)) => match x_adt_row(m, u) {
                Some(a) => !(matches!(a.kind, AdtKind::Struct) || matches!(a.kind, AdtKind::Enum)),
                None => true,
            },
            Some(_) => false,
            None => true,
        },
        None => true,
    }
}

fn x_rv_pun(m: &MirCrate, b: &Body, rv: &Rvalue, p: &Place, tm: &mut TyM) -> (r: bool)
    requires tym_ok(*m, *old(tm)),
    ensures tym_ok(*m, *final(tm)), rv_pun(*m, *b, *rv, *p) ==> r,
{
    match rv {
        Rvalue::Cast(_, o, ty) => x_pun(m, b, o, *ty, tm),
        Rvalue::Aggregate(ak, _) => x_agg_pun(m, b, ak, p),
        _ => false,
    }
}

pub fn x_kdisc(t: &Vec<bool>, kx: &KX, off: &Vec<usize>, i: usize, q: &Place) -> (r: bool)
    requires rpre(t@, off@, *kx, i),
    ensures kdisc(tview(t@, off@), kview(*kx, off@), i as nat, *q) ==> r,
{
    let y = q.local;
    let n = x_nd(&q.projection);
    let kk = kbx(t, &kx.k, off, i, y);
    (n == 0 && (kbx(t, &kx.o, off, i, y) || kbx(t, &kx.p, off, i, y)) && kk) || (n > 0 && kk) || x_kld(t, kx, off, i, q)
}

fn x_kcast(m: &MirCrate, tp: &TPol, b: &Body, t: &Vec<bool>, kx: &KX, off: &Vec<usize>, i: usize, o: &Operand, ty: Ty, tm: &mut TyM)
    -> (r: XV)
    requires rpre(t@, off@, *kx, i), tym_ok(*m, *old(tm)),
    ensures tym_ok(*m, *final(tm)), ({
        let x = kop(*m, *tp, *b, tview(t@, off@), kview(*kx, off@), i as nat, *o);
        let at = any_t(tview(t@, off@), i as nat, op_locals(*o));
        let u = apun(*m, *b, *o, ty) && at;
        kv_le((own(x), own(x), x.2 || (pun(*m, *b, *o, ty) && at), x.3 || u, x.4 || u), r)
    }),
{
    let x = x_kop(m, tp, b, t, kx, off, i, o, tm);
    let w = x.0 || x.1;
    let pn = x_pun(m, b, o, ty, tm);
    let at = x_op_t(t, off, i, o);
    let u = at && x_apun(m, b, o, ty, tm);
    (w, w, x.2 || (pn && at), x.3 || u, x.4 || u)
}

fn x_kagg(m: &MirCrate, tp: &TPol, b: &Body, t: &Vec<bool>, kx: &KX, off: &Vec<usize>, i: usize, ak: &AggregateKind, os: &Vec<Operand>,
    p: &Place, tm: &mut TyM) -> (r: XV)
    requires rpre(t@, off@, *kx, i), tym_ok(*m, *old(tm)),
    ensures tym_ok(*m, *final(tm)), kv_le(krv(*m, *tp, *b, tview(t@, off@), kview(*kx, off@), i as nat, Rvalue::Aggregate(*ak, *os), *p), r),
{
    let x = x_kops(m, tp, b, t, kx, off, i, os, tm);
    if x_agg_pun(m, b, ak, p) {
        let mut v: Vec<usize> = Vec::new();
        x_ops_locals(os, &mut v);
        proof { assert(nv(v@) =~= ops_locals(os@)); }
        let w = x.0 || x.1;
        let at = any_x(t, off, i, &v);
        let u = at && x_agg_apun(m, b, ak, p, tm);
        (w, w, x.2 || at, x.3 || u, x.4 || u)
    } else {
        x
    }
}

/// `krv` (only implied).
pub fn x_krv(m: &MirCrate, tp: &TPol, b: &Body, t: &Vec<bool>, kx: &KX, off: &Vec<usize>, i: usize, rv: &Rvalue, p: &Place, tm: &mut TyM)
    -> (r: XV)
    requires rpre(t@, off@, *kx, i), tym_ok(*m, *old(tm)),
    ensures tym_ok(*m, *final(tm)), kv_le(krv(*m, *tp, *b, tview(t@, off@), kview(*kx, off@), i as nat, *rv, *p), r),
{
    match rv {
        Rvalue::Use(o, _) | Rvalue::Repeat(o, _) => x_kop(m, tp, b, t, kx, off, i, o, tm),
        Rvalue::CopyForDeref(q) => x_krd(m, tp, b, t, kx, off, i, q, tm),
        Rvalue::Cast(_, o, ty) => x_kcast(m, tp, b, t, kx, off, i, o, *ty, tm),
        Rvalue::UnaryOp(op, o) => {
            if matches!(op, UnOp::PtrMetadata) {
                let mut v: Vec<usize> = Vec::new();
                x_op_idx(o, &mut v);
                proof { assert(nv(v@) =~= op_idx(*o)); }
                xall(any_x(t, off, i, &v))
            } else {
                let x = x_kop(m, tp, b, t, kx, off, i, o, tm);
                (x.0 || x.1, x.0 || x.1, x.2, x.3, x.4)
            }
        },
        Rvalue::BinaryOp(_, x, y) | Rvalue::CheckedBinaryOp(_, x, y) => {
            let a = x_kop(m, tp, b, t, kx, off, i, x, tm);
            let c = x_kop(m, tp, b, t, kx, off, i, y, tm);
            let w = a.0 || a.1 || c.0 || c.1;
            (w, w, a.2 || c.2, a.3 || c.3, a.4 || c.4)
        },
        Rvalue::Aggregate(ak, os) => x_kagg(m, tp, b, t, kx, off, i, ak, os, p, tm),
        Rvalue::Ref(_, _, q) | Rvalue::AddressOf(_, q) | Rvalue::Reborrow(_, _, q) => {
            let l = x_kld(t, kx, off, i, q);
            let n = x_nd(&q.projection);
            (l, l, kbx(t, &kx.k, off, i, q.local) || l, x_kl(t, kx, off, i, q.local, n) || l, x_klu1(t, kx, off, i, q.local, n) || l)
        },
        Rvalue::Discriminant(q) => {
            let w = x_kdisc(t, kx, off, i, q);
            (w, w, false, false, false)
        },
        Rvalue::Len(q) => {
            xall(x_idx_t(t, off, i, &q.projection))
        },
        Rvalue::ThreadLocalRef(_) => xall(false),
        Rvalue::Unknown(_) => xall(true),
    }
}

// ------------------------------------------------------------------ marks

/// Sets bit `x` of node `(i, l)` when the node is tainted (`km` on `Ok`).
pub fn mk(t: &Vec<bool>, x: &mut Vec<bool>, off: &Vec<usize>, i: usize, l: usize, ch: &mut bool) -> (r: Result<(), ()>)
    requires i + 1 < off@.len(), offs_ok(off@, (off@.len() - 1) as nat, t@.len()), old(x)@.len() == t@.len(),
    ensures final(x)@.len() == old(x)@.len(), *old(ch) ==> *final(ch), !*final(ch) ==> final(x)@ == old(x)@,
        r is Ok ==> km(tview(t@, off@), tview(final(x)@, off@), i as nat, l as nat),
{
    if get(t, off, i, l) { need(x, off, i, l, ch) } else { Ok(()) }
}

/// The marks' common ensures: the tables keep their lengths, and nothing changed unless `ch` was set.
pub open spec fn mk_post(t: Seq<bool>, off: Seq<usize>, a: KX, c: KX, ch0: bool, ch1: bool) -> bool {
    &&& kx_ok(t, off, c)
    &&& ch0 ==> ch1
    &&& !ch1 ==> kxe(a, c)
}

/// `klv` in the tables (`ot`: in the other context's).
fn x_klv(t: &Vec<bool>, kx: &mut KX, off: &Vec<usize>, i: usize, ot: bool, y: usize, n: usize, a: bool, d: bool, e: bool, ch: &mut bool)
    -> (r: Result<(), ()>)
    requires rpre(t@, off@, *old(kx), i),
    ensures mk_post(t@, off@, *old(kx), *final(kx), *old(ch), *final(ch)),
        r is Ok && !*final(ch) ==> klv(tview(t@, off@), sel(kview(*final(kx), off@), false, ot), i as nat, y as nat, n as nat, a, d, e),
{
    let x0 = n == 0 && a;
    let x1 = (n == 0 && d) || (n == 1 && a);
    let x2 = e || (n >= 1 && d) || (n >= 2 && a);
    if ot {
        if x0 { mk(t, &mut kx.q, off, i, y, ch)?; }
        if x1 { mk(t, &mut kx.q1, off, i, y, ch)?; }
        if x2 { mk(t, &mut kx.q2, off, i, y, ch)?; }
    } else {
        if x0 { mk(t, &mut kx.p, off, i, y, ch)?; }
        if x1 { mk(t, &mut kx.p1, off, i, y, ch)?; }
        if x2 { mk(t, &mut kx.p2, off, i, y, ch)?; }
    }
    Ok(())
}

/// `pun_ty` (exact).
fn x_pun_ty(m: &MirCrate, u: Ty) -> (r: bool)
    ensures r == pun_ty(*m, u),
{
    match x_rigid(m, u) {
        Some(RigidTy::Adt(_, _)) => match x_adt_row(m, u) {
            Some(a) => !(matches!(a.kind, AdtKind::Struct) || matches!(a.kind, AdtKind::Enum)),
            None => true,
        },
        Some(_) => false,
        None => true,
    }
}

/// `wpun` (only implied).
pub fn x_wpun(m: &MirCrate, b: &Body, p: &Place) -> (r: bool)
    ensures wpun(*m, *b, *p) ==> r,
{
    if p.local >= b.locals.len() { return true; }
    let ghost t0 = b.locals@[p.local as int].ty;
    let mut u = b.locals[p.local].ty;
    let mut k: usize = 0;
    while k < p.projection.len()
        invariant k <= p.projection@.len(), p.local < b.locals@.len(), t0 == b.locals@[p.local as int].ty,
            ttys_along(*m, t0, p.projection@, k as nat) == Some(u), !wpun_along(*m, t0, p.projection@, k as nat),
        decreases p.projection.len() - k,
    {
        if x_pun_ty(m, u) || matches!(p.projection[k], ProjectionElem::Downcast(_)) { return true; }
        proof { assert(!wpun_along(*m, t0, p.projection@, (k + 1) as nat)); }
        u = match x_tproj_ty(m, u, &p.projection[k]) {
            Some(v) => v,
            None => {
                if k + 1 < p.projection.len() { return true; }
                return false;
            },
        };
        k += 1;
    }
    false
}

/// A write that `wpun` holds for marks every table whenever it marks any: the pun class's catch, for every write the
/// rules make (they all go through `kwrite`).
pub proof fn lemma_kwrite_pun(m: MirCrate, b: Body, t: Seq<Seq<bool>>, kt: KTabs, i: nat, p: Place, v: KV)
    requires wpun(m, b, p), kwrite(m, b, t, kt, i, p, v), kany(v), nd(p.projection@) == 0,
    ensures km(t, kt.o, i, p.local as nat), km(t, kt.p, i, p.local as nat), km(t, kt.k, i, p.local as nat),
        km(t, kt.p1, i, p.local as nat), km(t, kt.p2, i, p.local as nat),
{}

/// `kwrite` of `v` (over-approximating `sv`) into place `p` of fn `i`.
fn x_kwrite(m: &MirCrate, b: &Body, t: &Vec<bool>, kx: &mut KX, off: &Vec<usize>, i: usize, p: &Place, Ghost(sv): Ghost<KV>, v: XV,
    ch: &mut bool) -> (r: Result<(), ()>)
    requires rpre(t@, off@, *old(kx), i), kv_le(sv, v),
    ensures mk_post(t@, off@, *old(kx), *final(kx), *old(ch), *final(ch)),
        r is Ok && !*final(ch) ==> kwrite(*m, *b, tview(t@, off@), kview(*final(kx), off@), i as nat, *p, sv),
{
    let v = if x_wpun(m, b, p) { xall(xany(v)) } else { v };
    let ghost k0 = *kx;
    let l = x_kld(t, kx, off, i, p);
    let n = x_nd(&p.projection);
    let o0 = n == 0;
    let z = p.local;
    if o0 && (v.0 || l) { mk(t, &mut kx.o, off, i, z, ch)?; }
    let ghost k1 = *kx;
    x_klv(t, kx, off, i, false, z, n, v.1 || l, v.3 || l, v.4 || l, ch)?;
    let ghost k2 = *kx;
    if v.2 || l { mk(t, &mut kx.k, off, i, z, ch)?; }
    proof { if !*ch { assert(kxe(k0, k1) && kxe(k1, k2) && kxe(k2, *kx)); assert(kview(*kx, off@) == kview(k0, off@)); } }
    Ok(())
}

/// The alias rule's tags at `z = rv` (`fr`: only free locals; `pn` over-approximates `rv_pun`).
fn x_kback(Ghost(m): Ghost<MirCrate>, Ghost(b): Ghost<Body>, fr: &Vec<bool>, t: &Vec<bool>, kx: &mut KX, off: &Vec<usize>, i: usize,
    rv: &Rvalue, p: &Place, pn: bool, ch: &mut bool) -> (r: Result<(), ()>)
    requires rpre(t@, off@, *old(kx), i), rv_pun(m, b, *rv, *p) ==> pn,
        forall|l: int| 0 <= l < fr@.len() && #[trigger] fr@[l] ==> lfree(m, b, l as nat),
    ensures mk_post(t@, off@, *old(kx), *final(kx), *old(ch), *final(ch)),
        r is Ok && !*final(ch) ==> kback(m, b, tview(t@, off@), kview(*final(kx), off@), i as nat, p.local as nat, *rv, *p),
{
    let z = p.local;
    if bit(fr, z) { proof { assert(lfree(m, b, z as nat)); } return Ok(()); }
    let ghost tv = tview(t@, off@);
    let ghost kv0 = kview(*kx, off@);
    let ghost k0 = *kx;
    let go = kbx(t, &kx.k, off, i, z) || (pn && get(t, off, i, z));
    if !go { return Ok(()); }
    let rd = x_rv_bases(rv);
    let brw = matches!(rv, Rvalue::AddressOf(_, _) | Rvalue::Ref(_, _, _) | Rvalue::Reborrow(_, _, _));
    let pj = x_rv_proj(rv);
    proof { assert(brw == rv_borrow(*rv)); }
    let mut k: usize = 0;
    while k < rd.len()
        invariant k <= rd@.len(), nv(rd@) == rv_bases(*rv), brw == rv_borrow(*rv), pj == rv_proj(*rv),
            rpre(t@, off@, *kx, i), tv == tview(t@, off@), kx_ok(t@, off@, k0),
            forall|l: int| 0 <= l < fr@.len() && #[trigger] fr@[l] ==> lfree(m, b, l as nat),
            *old(ch) ==> *ch, !*ch ==> kxe(k0, *kx), kxe(k0, *old(kx)),
            !*ch ==> forall|q: int| 0 <= q < k && alias_ok(m, b, *rv, #[trigger] rv_bases(*rv)[q]) ==> km(tv, tview(kx.k@, off@), i as nat, rv_bases(*rv)[q]),
        decreases rd.len() - k,
    {
        let x = rd[k];
        proof { assert(nv(rd@)[k as int] == x as nat); }
        if brw || pj || !bit(fr, x) { mk(t, &mut kx.k, off, i, x, ch)?; }
        proof { if (x as int) < fr@.len() && fr@[x as int] { assert(lfree(m, b, x as nat)); } }
        k += 1;
    }
    proof { if !*ch { assert(kview(*kx, off@) == kv0); } }
    Ok(())
}

/// `kl_op` (`fr`: only free locals).
fn x_kl_op(Ghost(m): Ghost<MirCrate>, Ghost(b): Ghost<Body>, fr: &Vec<bool>, t: &Vec<bool>, kx: &mut KX, off: &Vec<usize>, i: usize,
    o: &Operand, f: bool, c1: bool, c2: bool, ch: &mut bool) -> (r: Result<(), ()>)
    requires rpre(t@, off@, *old(kx), i), forall|l: int| 0 <= l < fr@.len() && #[trigger] fr@[l] ==> lfree(m, b, l as nat),
    ensures mk_post(t@, off@, *old(kx), *final(kx), *old(ch), *final(ch)),
        r is Ok && !*final(ch) ==> forall|sf: bool, s1: bool, s2: bool| (sf ==> f) && (s1 ==> c1) && (s2 ==> c2)
            ==> #[trigger] kl_op(m, b, tview(t@, off@), kview(*final(kx), off@), i as nat, *o, sf, s1, s2),
{
    match o {
        Operand::Copy(p) | Operand::Move(p) => {
            proof { if (p.local as int) < fr@.len() && fr@[p.local as int] { assert(lfree(m, b, p.local as nat)); } }
            if f || p.projection.len() > 0 || !bit(fr, p.local) { x_klv(t, kx, off, i, false, p.local, x_nd(&p.projection), false, c1, c2, ch)?; }
            Ok(())
        },
        _ => Ok(()),
    }
}

/// `kl_op` of every operand.
fn x_kl_ops(Ghost(m): Ghost<MirCrate>, Ghost(b): Ghost<Body>, fr: &Vec<bool>, t: &Vec<bool>, kx: &mut KX, off: &Vec<usize>, i: usize,
    os: &Vec<Operand>, f: bool, c1: bool, c2: bool, ch: &mut bool) -> (r: Result<(), ()>)
    requires rpre(t@, off@, *old(kx), i), forall|l: int| 0 <= l < fr@.len() && #[trigger] fr@[l] ==> lfree(m, b, l as nat),
    ensures mk_post(t@, off@, *old(kx), *final(kx), *old(ch), *final(ch)),
        r is Ok && !*final(ch) ==> forall|k: int, sf: bool, s1: bool, s2: bool| 0 <= k < os@.len() && (sf ==> f) && (s1 ==> c1) && (s2 ==> c2)
            ==> #[trigger] kl_op(m, b, tview(t@, off@), kview(*final(kx), off@), i as nat, os@[k], sf, s1, s2),
{
    let ghost k0 = *kx;
    let mut k: usize = 0;
    while k < os.len()
        invariant k <= os@.len(), rpre(t@, off@, *kx, i), kx_ok(t@, off@, k0), kxe(k0, *old(kx)), *old(ch) ==> *ch, !*ch ==> kxe(k0, *kx),
            forall|l: int| 0 <= l < fr@.len() && #[trigger] fr@[l] ==> lfree(m, b, l as nat),
            !*ch ==> forall|q: int, sf: bool, s1: bool, s2: bool| 0 <= q < k && (sf ==> f) && (s1 ==> c1) && (s2 ==> c2)
                ==> #[trigger] kl_op(m, b, tview(t@, off@), kview(*kx, off@), i as nat, os@[q], sf, s1, s2),
        decreases os.len() - k,
    {
        let ghost ka = *kx;
        x_kl_op(Ghost(m), Ghost(b), fr, t, kx, off, i, &os[k], f, c1, c2, ch)?;
        proof { if !*ch { assert(kview(*kx, off@) == kview(ka, off@)); } }
        k += 1;
    }
    Ok(())
}

/// The alias rule's addresses at `z = rv`.
#[verifier::spinoff_prover]
fn x_kl_back(m: &MirCrate, b: &Body, fr: &Vec<bool>, t: &Vec<bool>, kx: &mut KX, off: &Vec<usize>, i: usize, rv: &Rvalue, p: &Place,
    tm: &mut TyM, ch: &mut bool) -> (r: Result<(), ()>)
    requires rpre(t@, off@, *old(kx), i), tym_ok(*m, *old(tm)), forall|l: int| 0 <= l < fr@.len() && #[trigger] fr@[l] ==> lfree(*m, *b, l as nat),
    ensures mk_post(t@, off@, *old(kx), *final(kx), *old(ch), *final(ch)), tym_ok(*m, *final(tm)),
        r is Ok && !*final(ch) ==> kl_back(*m, *b, tview(t@, off@), kview(*final(kx), off@), i as nat, p.local as nat, *rv, *p),
{
    let z = p.local;
    if bit(fr, z) { proof { assert(lfree(*m, *b, z as nat)); } return Ok(()); }
    let ghost k0 = *kx;
    let c1 = x_kl(t, kx, off, i, z, 1);
    let c2 = x_kl(t, kx, off, i, z, 2);
    let f = x_rv_proj(rv);
    let zt = get(t, off, i, z);
    match rv {
        Rvalue::Ref(_, _, q) | Rvalue::AddressOf(_, q) | Rvalue::Reborrow(_, _, q) =>
            x_klv(t, kx, off, i, false, q.local, x_nd(&q.projection), c1, c2, c2, ch)?,
        Rvalue::CopyForDeref(q) => x_klv(t, kx, off, i, false, q.local, x_nd(&q.projection), false, c1, c2, ch)?,
        Rvalue::Use(o, _) | Rvalue::Repeat(o, _) | Rvalue::UnaryOp(_, o) =>
            x_kl_op(Ghost(*m), Ghost(*b), fr, t, kx, off, i, o, f, c1, c2, ch)?,
        Rvalue::Cast(_, o, ty) => {
            let u = zt && x_apun(m, b, o, *ty, tm);
            x_kl_op(Ghost(*m), Ghost(*b), fr, t, kx, off, i, o, f, c1 || u, c2 || u, ch)?;
        },
        Rvalue::BinaryOp(_, x, y) | Rvalue::CheckedBinaryOp(_, x, y) => {
            x_kl_op(Ghost(*m), Ghost(*b), fr, t, kx, off, i, x, f, c1, c2, ch)?;
            let ghost k1 = *kx;
            x_kl_op(Ghost(*m), Ghost(*b), fr, t, kx, off, i, y, f, c1, c2, ch)?;
            proof { if !*ch { assert(kview(*kx, off@) == kview(k1, off@)); } }
        },
        Rvalue::Aggregate(ak, os) => {
            let u = zt && x_agg_apun(m, b, ak, p, tm);
            x_kl_ops(Ghost(*m), Ghost(*b), fr, t, kx, off, i, os, f, c1 || u, c2 || u, ch)?;
        },
        _ => {},
    }
    proof { if !*ch { assert(kview(*kx, off@) == kview(k0, off@)); } }
    Ok(())
}

/// A borrow, into `z`, of its place's local's own storage.
fn x_kob(Ghost(m): Ghost<MirCrate>, Ghost(b): Ghost<Body>, fr: &Vec<bool>, t: &Vec<bool>, kx: &mut KX, off: &Vec<usize>, i: usize,
    rv: &Rvalue, z: usize, ch: &mut bool) -> (r: Result<(), ()>)
    requires rpre(t@, off@, *old(kx), i), forall|l: int| 0 <= l < fr@.len() && #[trigger] fr@[l] ==> lfree(m, b, l as nat),
    ensures mk_post(t@, off@, *old(kx), *final(kx), *old(ch), *final(ch)),
        r is Ok && !*final(ch) ==> kown_back(m, b, tview(t@, off@), kview(*final(kx), off@), i as nat, z as nat, *rv),
{
    match rv {
        Rvalue::Ref(_, _, q) | Rvalue::AddressOf(_, q) | Rvalue::Reborrow(_, _, q) => {
            proof { if (z as int) < fr@.len() && fr@[z as int] { assert(lfree(m, b, z as nat)); } }
            if !bit(fr, z) && x_nd(&q.projection) == 0 && get(t, off, i, z) {
                mk(t, &mut kx.o, off, i, q.local, ch)?;
            }
            Ok(())
        },
        _ => Ok(()),
    }
}

/// The assignment rule at `p = rv` of fn `i`.
#[verifier::spinoff_prover]
fn k_assign_pass(m: &MirCrate, tp: &TPol, b: &Body, fr: &Vec<bool>, t: &Vec<bool>, kx: &mut KX, off: &Vec<usize>, i: usize,
    p: &Place, rv: &Rvalue, tm: &mut TyM, ch: &mut bool) -> (r: Result<(), ()>)
    requires rpre(t@, off@, *old(kx), i), tym_ok(*m, *old(tm)), forall|l: int| 0 <= l < fr@.len() && #[trigger] fr@[l] ==> lfree(*m, *b, l as nat),
    ensures mk_post(t@, off@, *old(kx), *final(kx), *old(ch), *final(ch)), tym_ok(*m, *final(tm)),
        r is Ok && !*final(ch) ==> ({
            let (tv, kv) = (tview(t@, off@), kview(*final(kx), off@));
            &&& kwrite(*m, *b, tv, kv, i as nat, *p, krv(*m, *tp, *b, tv, kv, i as nat, *rv, *p))
            &&& kback(*m, *b, tv, kv, i as nat, p.local as nat, *rv, *p)
            &&& kown_back(*m, *b, tv, kv, i as nat, p.local as nat, *rv)
            &&& kl_back(*m, *b, tv, kv, i as nat, p.local as nat, *rv, *p)
        }),
{
    let ghost k0 = *kx;
    let ghost sv = krv(*m, *tp, *b, tview(t@, off@), kview(*kx, off@), i as nat, *rv, *p);
    let v = x_krv(m, tp, b, t, kx, off, i, rv, p, tm);
    let pn = x_rv_pun(m, b, rv, p, tm);
    x_kwrite(m, b, t, kx, off, i, p, Ghost(sv), v, ch)?;
    let ghost k1 = *kx;
    x_kback(Ghost(*m), Ghost(*b), fr, t, kx, off, i, rv, p, pn, ch)?;
    let ghost k2 = *kx;
    x_kob(Ghost(*m), Ghost(*b), fr, t, kx, off, i, rv, p.local, ch)?;
    let ghost k3 = *kx;
    x_kl_back(m, b, fr, t, kx, off, i, rv, p, tm, ch)?;
    proof {
        if !*ch {
            assert(kxe(k0, k1) && kxe(k1, k2) && kxe(k2, k3) && kxe(k3, *kx));
            assert(kview(*kx, off@) == kview(k3, off@));
            assert(kview(*kx, off@) == kview(k0, off@));
            assert(kview(*kx, off@) == kview(k1, off@));
            assert(kview(*kx, off@) == kview(k2, off@));
        }
    }
    Ok(())
}

/// The copy rule.
fn k_cno_pass(Ghost(m): Ghost<MirCrate>, Ghost(b): Ghost<Body>, fr: &Vec<bool>, t: &Vec<bool>, kx: &mut KX, off: &Vec<usize>, i: usize,
    c: &CopyNonOverlapping, ch: &mut bool) -> (r: Result<(), ()>)
    requires rpre(t@, off@, *old(kx), i), forall|l: int| 0 <= l < fr@.len() && #[trigger] fr@[l] ==> lfree(m, b, l as nat),
    ensures mk_post(t@, off@, *old(kx), *final(kx), *old(ch), *final(ch)),
        r is Ok && !*final(ch) ==> k_cno(m, b, tview(t@, off@), kview(*final(kx), off@), i as nat, *c),
{
    let ghost k0 = *kx;
    let ghost tv = tview(t@, off@);
    let mut sb: Vec<usize> = Vec::new();
    x_op_base(&c.src, &mut sb);
    let mut db: Vec<usize> = Vec::new();
    x_op_base(&c.dst, &mut db);
    proof { assert(nv(sb@) =~= op_base(c.src)); assert(nv(db@) =~= op_base(c.dst)); }
    let mut ci: Vec<usize> = Vec::new();
    x_op_locals(&c.src, &mut ci);
    x_op_idx(&c.dst, &mut ci);
    x_op_locals(&c.count, &mut ci);
    proof { assert(nv(ci@) =~= cno_in(*c)); }
    let cin = any_x(t, off, i, &ci) || x_op_t(t, off, i, &c.dst);
    if db.len() > 0 {
        let d = db[0];
        let dk = kbx(t, &kx.k, off, i, d);
        if cin { mk(t, &mut kx.k, off, i, d, ch)?; }
        let ghost k1 = *kx;
        if sb.len() > 0 {
            let s = sb[0];
            if dk && (!bit(fr, d) || x_op_proj(&c.dst)) && (!bit(fr, s) || x_op_proj(&c.src)) { mk(t, &mut kx.k, off, i, s, ch)?; }
            proof {
                if (d as int) < fr@.len() && fr@[d as int] { assert(lfree(m, b, d as nat)); }
                if (s as int) < fr@.len() && fr@[s as int] { assert(lfree(m, b, s as nat)); }
            }
        }
        proof { if !*ch { assert(kxe(k0, k1)); assert(kview(*kx, off@) == kview(k0, off@)); } }
    }
    Ok(())
}

fn x_kl_at(t: &Vec<bool>, kx: &KX, off: &Vec<usize>, i: usize, o: &Operand) -> (r: bool)
    requires rpre(t@, off@, *kx, i),
    ensures kl_at(tview(t@, off@), kview(*kx, off@), i as nat, *o) ==> r,
{
    match o { Operand::Copy(p) | Operand::Move(p) => x_kld(t, kx, off, i, p) || x_kl(t, kx, off, i, p.local, x_nd(&p.projection)), _ => false }
}

fn x_ond(o: &Operand) -> (r: usize)
    ensures r as nat == ond(*o),
{
    match o { Operand::Copy(p) | Operand::Move(p) => x_nd(&p.projection), _ => 0 }
}

/// `klv` at `n + 1` dereferences.
fn x_klv1(t: &Vec<bool>, kx: &mut KX, off: &Vec<usize>, i: usize, y: usize, n: usize, a: bool, d: bool, e: bool, ch: &mut bool) -> (r: Result<(), ()>)
    requires rpre(t@, off@, *old(kx), i),
    ensures mk_post(t@, off@, *old(kx), *final(kx), *old(ch), *final(ch)),
        r is Ok && !*final(ch) ==> klv(tview(t@, off@), kview(*final(kx), off@), i as nat, y as nat, n as nat + 1, a, d, e),
{
    x_klv(t, kx, off, i, false, y, if n == 0 { 1 } else { 2 }, a, d, e, ch)
}

/// The copy rule's addresses.
#[verifier::spinoff_prover]
fn kl_cno_pass(m: &MirCrate, tp: &TPol, b: &Body, fr: &Vec<bool>, t: &Vec<bool>, kx: &mut KX, off: &Vec<usize>, i: usize,
    c: &CopyNonOverlapping, tm: &mut TyM, ch: &mut bool) -> (r: Result<(), ()>)
    requires rpre(t@, off@, *old(kx), i), tym_ok(*m, *old(tm)), forall|l: int| 0 <= l < fr@.len() && #[trigger] fr@[l] ==> lfree(*m, *b, l as nat),
    ensures mk_post(t@, off@, *old(kx), *final(kx), *old(ch), *final(ch)), tym_ok(*m, *final(tm)),
        r is Ok && !*final(ch) ==> kl_cno(*m, *tp, *b, tview(t@, off@), kview(*final(kx), off@), i as nat, *c),
{
    let ghost k0 = *kx;
    let mut sb: Vec<usize> = Vec::new();
    x_op_base(&c.src, &mut sb);
    let mut db: Vec<usize> = Vec::new();
    x_op_base(&c.dst, &mut db);
    proof {
        assert(nv(sb@) =~= op_base(c.src));
        assert(nv(db@) =~= op_base(c.dst));
        assert(op_base(c.src).len() <= 1 && op_base(c.dst).len() <= 1);
    }
    if db.len() == 0 { return Ok(()); }
    let cn = x_kop(m, tp, b, t, kx, off, i, &c.count, tm);
    let l = x_kl_at(t, kx, off, i, &c.src) || x_kl_at(t, kx, off, i, &c.dst) || cn.0 || cn.1;
    let (sn, dn) = (x_ond(&c.src), x_ond(&c.dst));
    let d = db[0];
    let e2 = x_kl(t, kx, off, i, d, 2);
    let (a, e) = if sb.len() > 0 { (x_kl1(t, kx, off, i, sb[0], sn), x_kl(t, kx, off, i, sb[0], 2)) } else { (false, false) };
    proof {
        assert(nv(db@)[0] == d as nat);
        if sb@.len() > 0 { assert(nv(sb@)[0] == sb@[0] as nat); }
    }
    x_klv1(t, kx, off, i, d, dn, a || l, e || l, e || l, ch)?;
    let ghost k1 = *kx;
    if sb.len() > 0 {
        let y = sb[0];
        proof {
            if (d as int) < fr@.len() && fr@[d as int] { assert(lfree(*m, *b, d as nat)); }
            if (y as int) < fr@.len() && fr@[y as int] { assert(lfree(*m, *b, y as nat)); }
        }
        if (!bit(fr, d) || x_op_proj(&c.dst)) && (!bit(fr, y) || x_op_proj(&c.src)) { x_klv1(t, kx, off, i, y, sn, false, e2, e2, ch)?; }
    }
    proof { if !*ch { assert(kxe(k0, k1)); assert(kview(*kx, off@) == kview(k0, off@)); assert(kview(k1, off@) == kview(k0, off@)); } }
    Ok(())
}

// ------------------------------------------------------------------ calls and drops

/// `ret_in` (only implied): taint enters the call or the callee may originate it, and the target is no `verdict` root,
/// and, followed, its return local is tainted.
#[allow(unused_variables)]
pub fn x_rc(Ghost(m): Ghost<MirCrate>, Ghost(pol): Ghost<Policy>, Ghost(tp): Ghost<TPol>, tabs: &Vec<FnTab>, off: &Vec<usize>, t: &Vec<bool>,
    o: &Vec<bool>, i: usize, func: &Operand, args: &Vec<Operand>, cal: Option<usize>, tgt: Option<usize>) -> (r: (bool, bool))
    requires tabs_ok(m, pol, tp, tabs@, off@, t@.len()), i < tabs@.len(), o@.len() == tabs@.len(),
        match cal { Some(j) => callee_of(m, *func) matches Some((j2, _)) && j2 == j as nat && j < tabs@.len(), None => callee_of(m, *func) is None },
        on(tgt) == call_target(m, *func, args@.len()), tgt matches Some(j) ==> j < tabs@.len(),
    ensures ret_in(m, pol, tp, tview(t@, off@), o@, i as nat, *func, args@) ==> r.0,
        call_in(m, tp, tview(t@, off@), i as nat, *func, args@) || call_orig(m, o@, *func) ==> r.1,
{
    let ghost tv = tview(t@, off@);
    let mut tin = x_op_t(t, off, i, func);
    let mut k: usize = 0;
    while k < args.len()
        invariant k <= args@.len(), tabs_ok(m, pol, tp, tabs@, off@, t@.len()), i < tabs@.len(), tv == tview(t@, off@),
            (any_t(tv, i as nat, op_locals(*func)) || exists|q: int| 0 <= q < k && #[trigger] any_t(tv, i as nat, op_locals(args@[q]))) ==> tin,
        decreases args.len() - k,
    {
        if x_op_t(t, off, i, &args[k]) { tin = true; }
        k += 1;
    }
    proof {
        if call_in(m, tp, tv, i as nat, *func, args@) && !any_t(tv, i as nat, op_locals(*func)) {
            let q = choose|q: int| 0 <= q < args@.len() && #[trigger] carries(m, tp, tv, i as nat, *func, args@, q);
            assert(any_t(tv, i as nat, op_locals(args@[q])));
        }
    }
    let org = match cal { Some(j) => o[j], None => false };
    let ok = match tgt {
        Some(j) => {
            proof { assert(tab_ok(m, pol, tp, j as nat, tabs@[j as int])); }
            !tabs[j].vr && (!tabs[j].fo || get(t, off, j, 0))
        },
        None => true,
    };
    ((tin || org) && ok, tin || org)
}

/// Per argument: what it yields, over-approximating `kop`.
fn x_args_kv(m: &MirCrate, tp: &TPol, b: &Body, t: &Vec<bool>, kx: &KX, off: &Vec<usize>, i: usize, args: &Vec<Operand>, tm: &mut TyM)
    -> (r: Vec<XV>)
    requires rpre(t@, off@, *kx, i), tym_ok(*m, *old(tm)),
    ensures tym_ok(*m, *final(tm)), r@.len() == args@.len(),
        forall|k: int| 0 <= k < args@.len() ==> kv_le(#[trigger] kop(*m, *tp, *b, tview(t@, off@), kview(*kx, off@), i as nat, args@[k]), r@[k]),
{
    let ghost tv = tview(t@, off@);
    let ghost kv = kview(*kx, off@);
    let mut r: Vec<XV> = Vec::new();
    let mut k: usize = 0;
    while k < args.len()
        invariant k <= args@.len(), r@.len() == k, rpre(t@, off@, *kx, i), tym_ok(*m, *tm), tv == tview(t@, off@), kv == kview(*kx, off@),
            forall|q: int| 0 <= q < k ==> kv_le(#[trigger] kop(*m, *tp, *b, tv, kv, i as nat, args@[q]), r@[q]),
        decreases args.len() - k,
    {
        let x = x_kop(m, tp, b, t, kx, off, i, &args[k], tm);
        r.push(x);
        k += 1;
    }
    r
}

/// The callee's parameters: `k + 1` takes argument `k`'s bits (`av`).
#[allow(unused_variables)]
fn k_fwd(Ghost(m): Ghost<MirCrate>, Ghost(tp): Ghost<TPol>, Ghost(b): Ghost<Body>, Ghost(kv): Ghost<KTabs>, t: &Vec<bool>, kx: &mut KX,
    off: &Vec<usize>, i: usize, j: usize, Ghost(args): Ghost<Seq<Operand>>, av: &Vec<XV>, ch: &mut bool) -> (r: Result<(), ()>)
    requires rpre(t@, off@, *old(kx), i), j + 1 < off@.len(), av@.len() == args.len(),
        forall|k: int| 0 <= k < args.len() ==> kv_le(#[trigger] kop(m, tp, b, tview(t@, off@), kv, i as nat, args[k]), av@[k]),
    ensures mk_post(t@, off@, *old(kx), *final(kx), *old(ch), *final(ch)),
        r is Ok && !*final(ch) ==> forall|k: int| 0 <= k < args.len() ==> {
            let x = #[trigger] kop(m, tp, b, tview(t@, off@), kv, i as nat, args[k]);
            &&& x.0 ==> km(tview(t@, off@), tview(final(kx).o@, off@), j as nat, (k + 1) as nat)
            &&& x.2 ==> km(tview(t@, off@), tview(final(kx).k@, off@), j as nat, (k + 1) as nat)
        },
{
    let ghost k0 = *kx;
    let ghost tv = tview(t@, off@);
    let mut k: usize = 0;
    while k < av.len()
        invariant k <= av@.len(), av@.len() == args.len(), rpre(t@, off@, *kx, i), j + 1 < off@.len(), tv == tview(t@, off@), kx_ok(t@, off@, k0),
            forall|q: int| 0 <= q < args.len() ==> kv_le(#[trigger] kop(m, tp, b, tv, kv, i as nat, args[q]), av@[q]),
            *old(ch) ==> *ch, !*ch ==> kxe(k0, *kx), kxe(k0, *old(kx)),
            !*ch ==> forall|q: int| 0 <= q < k ==> {
                &&& av@[q].0 ==> km(tv, tview(kx.o@, off@), j as nat, (q + 1) as nat)
                &&& av@[q].2 ==> km(tv, tview(kx.k@, off@), j as nat, (q + 1) as nat)
            },
        decreases av.len() - k,
    {
        if k >= usize::MAX - 1 { return Err(()); }
        let x = av[k];
        let ghost ka = *kx;
        if x.0 { mk(t, &mut kx.o, off, j, k + 1, ch)?; }
        let ghost kb1 = *kx;
        if x.2 { mk(t, &mut kx.k, off, j, k + 1, ch)?; }
        proof { if !*ch { assert(kxe(ka, kb1) && kxe(kb1, *kx)); } }
        k += 1;
    }
    proof {
        if !*ch {
            assert forall|q: int| 0 <= q < args.len() implies {
                let x = #[trigger] kop(m, tp, b, tv, kv, i as nat, args[q]);
                &&& x.0 ==> km(tv, tview(kx.o@, off@), j as nat, (q + 1) as nat)
                &&& x.2 ==> km(tv, tview(kx.k@, off@), j as nat, (q + 1) as nat)
            } by {
                assert(kv_le(kop(m, tp, b, tv, kv, i as nat, args[q]), av@[q]));
            }
        }
    }
    Ok(())
}

/// The callee's parameters' address bits (`kl_fwd`), in the tables or (`ot`) the other context's.
fn x_kl_fwd(Ghost(m): Ghost<MirCrate>, Ghost(tp): Ghost<TPol>, Ghost(b): Ghost<Body>, t: &Vec<bool>, kx: &mut KX,
    off: &Vec<usize>, i: usize, ot: bool, j: usize, Ghost(args): Ghost<Seq<Operand>>, av: &Vec<XV>, ch: &mut bool) -> (r: Result<(), ()>)
    requires rpre(t@, off@, *old(kx), i), j + 1 < off@.len(), av@.len() == args.len(),
        forall|k: int| 0 <= k < args.len() ==> kv_le(#[trigger] kop(m, tp, b, tview(t@, off@), kview(*old(kx), off@), i as nat, args[k]), av@[k]),
    ensures mk_post(t@, off@, *old(kx), *final(kx), *old(ch), *final(ch)),
        r is Ok && !*final(ch) ==> kl_fwd(m, tp, b, tview(t@, off@), kview(*final(kx), off@), sel(kview(*final(kx), off@), false, ot), i as nat, j as nat, args),
{
    let ghost k0 = *kx;
    let ghost tv = tview(t@, off@);
    let ghost kv = kview(k0, off@);
    let mut k: usize = 0;
    while k < av.len()
        invariant k <= av@.len(), av@.len() == args.len(), rpre(t@, off@, *kx, i), j + 1 < off@.len(), tv == tview(t@, off@), kx_ok(t@, off@, k0),
            kv == kview(k0, off@), *old(ch) ==> *ch, !*ch ==> kxe(k0, *kx), kxe(k0, *old(kx)),
            !*ch ==> forall|q: int| 0 <= q < k ==> klv(tv, sel(kview(*kx, off@), false, ot), j as nat, (q + 1) as nat, 0, (#[trigger] av@[q]).1, av@[q].3, av@[q].4),
        decreases av.len() - k,
    {
        if k >= usize::MAX - 1 { return Err(()); }
        let x = av[k];
        let ghost ka = *kx;
        x_klv(t, kx, off, j, ot, k + 1, 0, x.1, x.3, x.4, ch)?;
        proof { if !*ch { assert(kview(*kx, off@) == kview(ka, off@)); } }
        k += 1;
    }
    proof {
        if !*ch {
            assert(kview(*kx, off@) == kv);
            assert forall|q: int| 0 <= q < args.len() implies {
                let x = #[trigger] kop(m, tp, b, tv, kv, i as nat, args[q]);
                klv(tv, sel(kv, false, ot), j as nat, (q + 1) as nat, 0, x.1, x.3, x.4)
            } by {
                assert(kv_le(kop(m, tp, b, tv, kv, i as nat, args[q]), av@[q]));
            }
        }
    }
    Ok(())
}

/// Argument `k`'s base local takes the tag bit when `bk[k]` (over-approximating `kback_in`).
fn k_args_back(Ghost(m): Ghost<MirCrate>, Ghost(pol): Ghost<Policy>, Ghost(tp): Ghost<TPol>, Ghost(o): Ghost<Seq<bool>>, Ghost(b): Ghost<Body>,
    Ghost(kv): Ghost<KTabs>, fr: &Vec<bool>, t: &Vec<bool>, kx: &mut KX, off: &Vec<usize>, i: usize, Ghost(func): Ghost<Operand>,
    args: &Vec<Operand>, Ghost(dest): Ghost<Place>, bk: &Vec<bool>, ch: &mut bool) -> (r: Result<(), ()>)
    requires rpre(t@, off@, *old(kx), i), bk@.len() == args@.len(),
        forall|l: int| 0 <= l < fr@.len() && #[trigger] fr@[l] ==> lfree(m, b, l as nat),
        forall|k: int| 0 <= k < args@.len() && op_base(args@[k]).len() > 0
            && #[trigger] kback_in(m, pol, tp, tview(t@, off@), o, kv, i as nat, b, func, args@, dest, k, op_base(args@[k])[0]) ==> bk@[k],
    ensures mk_post(t@, off@, *old(kx), *final(kx), *old(ch), *final(ch)),
        r is Ok && !*final(ch) ==> forall|k: int, q: int| 0 <= k < args@.len() && 0 <= q < op_base(args@[k]).len()
            && (!lfree(m, b, #[trigger] op_base(args@[k])[q]) || op_proj(args@[k]))
            && kback_in(m, pol, tp, tview(t@, off@), o, kv, i as nat, b, func, args@, dest, k, op_base(args@[k])[q])
            ==> km(tview(t@, off@), tview(final(kx).k@, off@), i as nat, op_base(args@[k])[q]),
{
    let ghost k0 = *kx;
    let ghost tv = tview(t@, off@);
    let mut k: usize = 0;
    while k < args.len()
        invariant k <= args@.len(), bk@.len() == args@.len(), rpre(t@, off@, *kx, i), tv == tview(t@, off@), kx_ok(t@, off@, k0),
            forall|l: int| 0 <= l < fr@.len() && #[trigger] fr@[l] ==> lfree(m, b, l as nat),
            forall|kk: int| 0 <= kk < args@.len() && op_base(args@[kk]).len() > 0
                && #[trigger] kback_in(m, pol, tp, tv, o, kv, i as nat, b, func, args@, dest, kk, op_base(args@[kk])[0]) ==> bk@[kk],
            *old(ch) ==> *ch, !*ch ==> kxe(k0, *kx), kxe(k0, *old(kx)),
            !*ch ==> forall|kk: int, q: int| 0 <= kk < k && 0 <= q < op_base(args@[kk]).len()
                && (!lfree(m, b, #[trigger] op_base(args@[kk])[q]) || op_proj(args@[kk])) && bk@[kk]
                ==> km(tv, tview(kx.k@, off@), i as nat, op_base(args@[kk])[q]),
        decreases args.len() - k,
    {
        let mut ys: Vec<usize> = Vec::new();
        x_op_base(&args[k], &mut ys);
        proof { assert(nv(ys@) =~= op_base(args@[k as int])); }
        if bk[k] && ys.len() > 0 {
            let y = ys[0];
            proof { if (y as int) < fr@.len() && fr@[y as int] { assert(lfree(m, b, y as nat)); } }
            if !bit(fr, y) || x_op_proj(&args[k]) { mk(t, &mut kx.k, off, i, y, ch)?; }
        }
        k += 1;
    }
    proof {
        if !*ch {
            assert forall|kk: int, q: int| 0 <= kk < args@.len() && 0 <= q < op_base(args@[kk]).len()
                && (!lfree(m, b, #[trigger] op_base(args@[kk])[q]) || op_proj(args@[kk]))
                && kback_in(m, pol, tp, tv, o, kv, i as nat, b, func, args@, dest, kk, op_base(args@[kk])[q])
                implies km(tv, tview(kx.k@, off@), i as nat, op_base(args@[kk])[q]) by {
                assert(q == 0);
            }
        }
    }
    Ok(())
}

/// The arguments' bits, joined (`kops`, only implied).
fn x_join(Ghost(m): Ghost<MirCrate>, Ghost(tp): Ghost<TPol>, Ghost(b): Ghost<Body>, Ghost(t): Ghost<Seq<Seq<bool>>>, Ghost(kt): Ghost<KTabs>,
    Ghost(i): Ghost<nat>, Ghost(args): Ghost<Seq<Operand>>, av: &Vec<XV>) -> (r: XV)
    requires av@.len() == args.len(), forall|k: int| 0 <= k < args.len() ==> kv_le(#[trigger] kop(m, tp, b, t, kt, i, args[k]), av@[k]),
    ensures kv_le(kops(m, tp, b, t, kt, i, args), r),
{
    let mut r = xall(false);
    let mut k: usize = 0;
    while k < av.len()
        invariant k <= av@.len(), av@.len() == args.len(), forall|q: int| 0 <= q < args.len() ==> kv_le(#[trigger] kop(m, tp, b, t, kt, i, args[q]), av@[q]),
            forall|q: int| 0 <= q < k ==> kv_le(#[trigger] kop(m, tp, b, t, kt, i, args[q]), r),
        decreases av.len() - k,
    {
        let x = av[k];
        r = (r.0 || x.0, r.1 || x.1, r.2 || x.2, r.3 || x.3, r.4 || x.4);
        k += 1;
    }
    r
}

/// Local `y`'s type reaches no enum (only implied).
fn x_lef(m: &MirCrate, b: &Body, y: usize, tm: &mut TyM) -> (r: bool)
    requires tym_ok(*m, *old(tm)),
    ensures tym_ok(*m, *final(tm)), r ==> lef(*m, *b, y as nat),
{
    y < b.locals.len() && m_efree(m, b.locals[y].ty, tm)
}

/// `kret` (only implied), the callee's tables this context's or (`ot`) the other's; `jv` joins the arguments' bits.
#[allow(unused_variables)]
fn x_kret(m: &MirCrate, Ghost(pol): Ghost<Policy>, tp: &TPol, Ghost(b): Ghost<Body>, tabs: &Vec<FnTab>, off: &Vec<usize>, t: &Vec<bool>,
    Ghost(o): Ghost<Seq<bool>>, kx: &KX, i: usize, ot: bool, Ghost(func): Ghost<Operand>, Ghost(args): Ghost<Seq<Operand>>, rc: bool, jv: XV, tgt: Option<usize>) -> (v: XV)
    requires tabs_ok(*m, pol, *tp, tabs@, off@, t@.len()), kx_ok(t@, off@, *kx), i < tabs@.len(), tgt matches Some(j) ==> j < tabs@.len(),
        on(tgt) == call_target(*m, func, args.len()), ret_in(*m, pol, *tp, tview(t@, off@), o, i as nat, func, args) ==> rc,
        kv_le(kops(*m, *tp, b, tview(t@, off@), kview(*kx, off@), i as nat, args), jv),
    ensures kv_le(kret(*m, pol, *tp, tview(t@, off@), o, kview(*kx, off@), sel(kview(*kx, off@), false, ot), i as nat, b, func, args), v),
{
    match tgt {
        Some(j) => {
            proof { assert(tab_ok(*m, pol, *tp, j as nat, tabs@[j as int])); }
            if tabs[j].fo {
                if !rc { return xall(false); }
                let (p, p1, p2) = if ot { (kbx(t, &kx.q, off, j, 0), kbx(t, &kx.q1, off, j, 0), kbx(t, &kx.q2, off, j, 0)) }
                    else { (kbx(t, &kx.p, off, j, 0), kbx(t, &kx.p1, off, j, 0), kbx(t, &kx.p2, off, j, 0)) };
                (kbx(t, &kx.o, off, j, 0), p, kbx(t, &kx.k, off, j, 0), p1, p2)
            } else if tabs[j].has_body && !tabs[j].analysed {
                // a root: its result's tags only when an argument's may be secret (`root_fn`)
                (rc, rc, rc && jv.2, rc, rc)
            } else if tabs[j].hx {
                // a heap row: its own bytes only when an argument's own bytes may be secret (`hrow`)
                let w = rc && (jv.0 || jv.1);
                (w, w, rc, rc && jv.3, rc && jv.4)
            } else { xall(rc) }
        },
        None => xall(rc),
    }
}

/// `kl_ret` for argument `k` (only implied; `kc` over-approximates `kcond`, `fr` holds only free locals).
#[allow(unused_variables)]
fn x_kl_ret(m: &MirCrate, Ghost(pol): Ghost<Policy>, tp: &TPol, b: &Body, tabs: &Vec<FnTab>, off: &Vec<usize>, fr: &Vec<bool>, t: &Vec<bool>,
    Ghost(o): Ghost<Seq<bool>>, kx: &KX, i: usize, ot: bool, Ghost(func): Ghost<Operand>, args: &Vec<Operand>, dest: &Place, kc: bool, av: &Vec<XV>,
    tgt: Option<usize>, k: usize) -> (r: (bool, bool))
    requires tabs_ok(*m, pol, *tp, tabs@, off@, t@.len()), kx_ok(t@, off@, *kx), i < tabs@.len(), tgt matches Some(j) ==> j < tabs@.len(),
        on(tgt) == call_target(*m, func, args@.len()), k < args@.len(), av@.len() == args@.len(),
        kcond(*m, *tp, tview(t@, off@), o, i as nat, *b, func, args@, *dest) ==> kc,
        forall|l: int| 0 <= l < fr@.len() && #[trigger] fr@[l] ==> lfree(*m, *b, l as nat),
        forall|q: int| 0 <= q < args@.len() ==> kv_le(#[trigger] kop(*m, *tp, *b, tview(t@, off@), kview(*kx, off@), i as nat, args@[q]), av@[q]),
    ensures ({
        let kv = kview(*kx, off@);
        let e = kl_ret(*m, pol, *tp, tview(t@, off@), o, kv, sel(kv, false, ot), i as nat, *b, func, args@, *dest, k as int);
        (e.0 ==> r.0) && (e.1 ==> r.1)
    }),
{
    match tgt {
        Some(j) => {
            proof { assert(tab_ok(*m, pol, *tp, j as nat, tabs@[j as int])); }
            if tabs[j].fo {
                if k >= usize::MAX - 1 { return (true, true); }
                if ot { (kbx(t, &kx.q1, off, j, k + 1), kbx(t, &kx.q2, off, j, k + 1)) } else { (kbx(t, &kx.p1, off, j, k + 1), kbx(t, &kx.p2, off, j, k + 1)) }
            } else if tabs[j].hx {
                let d = dest.local;
                let mut x = false;
                if let Some(crate::sem_heap::HeapFn::WriteBytes) = tabs[j].hm {
                    if args.len() > 1 {
                        proof { assert(kv_le(kop(*m, *tp, *b, tview(t@, off@), kview(*kx, off@), i as nat, args@[1]), av@[1])); }
                        x = av[1].0 || av[1].1;
                    }
                }
                proof { if (d as int) < fr@.len() && fr@[d as int] { assert(lfree(*m, *b, d as nat)); } }
                (x, x || (!bit(fr, d) && x_klu1(t, kx, off, i, d, 0)))
            } else { (kc, kc) }
        },
        None => (kc, kc),
    }
}

/// A call's addresses (`kl_call`), run in the callee's context `c` from context `cx`.
#[allow(unused_variables)]
#[verifier::spinoff_prover]
fn kl_call_pass(m: &MirCrate, Ghost(pol): Ghost<Policy>, tp: &TPol, tabs: &Vec<FnTab>, off: &Vec<usize>, i: usize, b: &Body,
    Ghost(func): Ghost<Operand>, args: &Vec<Operand>, dest: &Place, tgt: Option<usize>, fr: &Vec<bool>, t: &Vec<bool>, Ghost(o): Ghost<Seq<bool>>,
    kx: &mut KX, cx: bool, c: bool, kc: bool, av: &Vec<XV>, ch: &mut bool) -> (r: Result<(), ()>)
    requires tabs_ok(*m, pol, *tp, tabs@, off@, t@.len()), i < tabs@.len(), kx_ok(t@, off@, *old(kx)), av@.len() == args@.len(),
        on(tgt) == call_target(*m, func, args@.len()), tgt matches Some(j) ==> j < tabs@.len(),
        kcond(*m, *tp, tview(t@, off@), o, i as nat, *b, func, args@, *dest) ==> kc,
        forall|l: int| 0 <= l < fr@.len() && #[trigger] fr@[l] ==> lfree(*m, *b, l as nat),
        forall|q: int| 0 <= q < args@.len() ==> kv_le(#[trigger] kop(*m, *tp, *b, tview(t@, off@), kview(*old(kx), off@), i as nat, args@[q]), av@[q]),
    ensures mk_post(t@, off@, *old(kx), *final(kx), *old(ch), *final(ch)),
        r is Ok && !*final(ch) ==> kl_call(*m, pol, *tp, tview(t@, off@), o, kview(*final(kx), off@), cx, c, i as nat, *b, func, args@, *dest),
{
    let ghost k0 = *kx;
    let ghost tv = tview(t@, off@);
    let ghost kv = kview(k0, off@);
    let ot = c != cx;
    let d = dest.local;
    if let Some(j) = tgt {
        proof { assert(tab_ok(*m, pol, *tp, j as nat, tabs@[j as int])); }
        if tabs[j].has_body {
            x_kl_fwd(Ghost(*m), Ghost(*tp), Ghost(*b), t, kx, off, i, cx, j, Ghost(args@), av, ch)?;
            if *ch { return Ok(()); }
            proof { assert(kview(*kx, off@) == kv); }
            if c { x_kl_fwd(Ghost(*m), Ghost(*tp), Ghost(*b), t, kx, off, i, ot, j, Ghost(args@), av, ch)?; }
            if *ch { return Ok(()); }
            proof { assert(kview(*kx, off@) == kv); }
        }
        if tabs[j].fo && !bit(fr, d) {
            let c1 = x_kl(t, kx, off, i, d, 1);
            let c2 = x_kl(t, kx, off, i, d, 2);
            x_klv(t, kx, off, j, ot, 0, 0, false, c1, c2, ch)?;
        }
        proof {
            if (d as int) < fr@.len() && fr@[d as int] { assert(lfree(*m, *b, d as nat)); }
            if !*ch { assert(kview(*kx, off@) == kv); }
        }
    }
    if *ch { return Ok(()); }
    let mut k: usize = 0;
    while k < args.len()
        invariant k <= args@.len(), tabs_ok(*m, pol, *tp, tabs@, off@, t@.len()), i < tabs@.len(), kx_ok(t@, off@, *kx), av@.len() == args@.len(),
            on(tgt) == call_target(*m, func, args@.len()), tgt matches Some(j) ==> j < tabs@.len(), ot == (c != cx),
            kcond(*m, *tp, tv, o, i as nat, *b, func, args@, *dest) ==> kc, tv == tview(t@, off@), kx_ok(t@, off@, k0), kv == kview(k0, off@),
            forall|l: int| 0 <= l < fr@.len() && #[trigger] fr@[l] ==> lfree(*m, *b, l as nat),
            forall|q: int| 0 <= q < args@.len() ==> kv_le(#[trigger] kop(*m, *tp, *b, tv, kv, i as nat, args@[q]), av@[q]),
            !*ch, kxe(k0, *kx), kxe(k0, *old(kx)), !*old(ch),
            forall|q: int| 0 <= q < k ==> {
                let e = kl_ret(*m, pol, *tp, tv, o, kv, sel(kv, cx, c), i as nat, *b, func, args@, *dest, q);
                kl_op(*m, *b, tv, kv, i as nat, #[trigger] args@[q], false, e.0, e.1)
            },
        decreases args.len() - k,
    {
        proof { assert(kview(*kx, off@) == kv); }
        let e = x_kl_ret(m, Ghost(pol), tp, b, tabs, off, fr, t, Ghost(o), kx, i, ot, Ghost(func), args, dest, kc, av, tgt, k);
        x_kl_op(Ghost(*m), Ghost(*b), fr, t, kx, off, i, &args[k], false, e.0, e.1, ch)?;
        if *ch { return Ok(()); }
        proof { assert(kview(*kx, off@) == kv); }
        k += 1;
    }
    proof { assert(kview(*kx, off@) == kv); }
    Ok(())
}

/// The call rule at one call site of fn `i`, in context `cx`.
#[allow(unused_variables)]
#[verifier::spinoff_prover]
fn k_call_pass(m: &MirCrate, Ghost(pol): Ghost<Policy>, tp: &TPol, tabs: &Vec<FnTab>, off: &Vec<usize>, i: usize, b: &Body,
    func: &Operand, args: &Vec<Operand>, dest: &Place, cal: Option<usize>, tgt: Option<usize>, t: &Vec<bool>, o: &Vec<bool>,
    kx: &mut KX, cx: bool, tm: &mut TyM, ch: &mut bool) -> (r: Result<(), ()>)
    requires tabs_ok(*m, pol, *tp, tabs@, off@, t@.len()), i < tabs@.len(), tabs@[i as int].analysed, inst_body(*m, i as nat) == Some(*b),
        o@.len() == tabs@.len(), kx_ok(t@, off@, *old(kx)), tym_ok(*m, *old(tm)),
        match cal { Some(j) => callee_of(*m, *func) matches Some((j2, _)) && j2 == j as nat && j < tabs@.len(), None => callee_of(*m, *func) is None },
        on(tgt) == call_target(*m, *func, args@.len()), tgt matches Some(j) ==> j < tabs@.len(),
    ensures mk_post(t@, off@, *old(kx), *final(kx), *old(ch), *final(ch)), tym_ok(*m, *final(tm)),
        r is Ok && !*final(ch) ==> k_call(*m, pol, *tp, tview(t@, off@), o@, kview(*final(kx), off@), cx, i as nat, *b, *func, args@, *dest),
{
    let tab = &tabs[i];
    proof { assert(tab_ok(*m, pol, *tp, i as nat, *tab)); }
    let ghost k0 = *kx;
    let ghost tv = tview(t@, off@);
    let ghost kv = kview(*kx, off@);
    let (rc, cin) = x_rc(Ghost(*m), Ghost(pol), Ghost(*tp), tabs, off, t, o, i, func, args, cal, tgt);
    let d = dest.local;
    let kc = cin || (get(t, off, i, d) && !bit(&tab.fr, d));
    proof {
        if (d as int) < tab.fr@.len() && tab.fr@[d as int] { assert(lfree(*m, *b, d as nat)); }
        if kcond(*m, *tp, tv, o@, i as nat, *b, *func, args@, *dest) { assert(kc); }
    }
    let av = x_args_kv(m, tp, b, t, kx, off, i, args, tm);
    let jv = x_join(Ghost(*m), Ghost(*tp), Ghost(*b), Ghost(tv), Ghost(kv), Ghost(i as nat), Ghost(args@), &av);
    // the callee's context: the clean one when no argument carries a secret address near its own storage (`kcl`)
    let c = !jv.1 && !jv.3;
    let ot = c != cx;
    let v = x_kret(m, Ghost(pol), tp, Ghost(*b), tabs, off, t, Ghost(o@), kx, i, ot, Ghost(*func), Ghost(args@), rc, jv, tgt);
    let fo = match tgt { Some(j) => { proof { assert(tab_ok(*m, pol, *tp, j as nat, tabs@[j as int])); } tabs[j].fo }, None => false };
    let ghost sv = kret(*m, pol, *tp, tv, o@, kv, sel(kv, cx, c), i as nat, *b, *func, args@);
    proof { assert(sel(kv, cx, c) == sel(kv, false, ot)); assert(kv_le(sv, v)); }
    let mut bk: Vec<bool> = Vec::new();
    let mut k: usize = 0;
    while k < args.len()
        invariant k <= args@.len(), bk@.len() == k, rpre(t@, off@, *kx, i), tym_ok(*m, *tm), tv == tview(t@, off@), kv == kview(*kx, off@),
            tabs_ok(*m, pol, *tp, tabs@, off@, t@.len()), tgt matches Some(j) ==> j < tabs@.len(), on(tgt) == call_target(*m, *func, args@.len()),
            kcond(*m, *tp, tv, o@, i as nat, *b, *func, args@, *dest) ==> kc,
            fo == (tgt matches Some(j) && follows(*m, pol, *tp, j as nat)),
            *tab == tabs@[i as int], i < tabs@.len(), d == dest.local, inst_body(*m, i as nat) == Some(*b),
            forall|q: int| 0 <= q < k && op_base(args@[q]).len() > 0
                && #[trigger] kback_in(*m, pol, *tp, tv, o@, kv, i as nat, *b, *func, args@, *dest, q, op_base(args@[q])[0]) ==> bk@[q],
        decreases args.len() - k,
    {
        let mut ys: Vec<usize> = Vec::new();
        x_op_base(&args[k], &mut ys);
        proof { assert(nv(ys@) =~= op_base(args@[k as int])); }
        let y = if ys.len() > 0 { ys[0] } else { 0 };
        proof {
            assert(tab_ok(*m, pol, *tp, i as nat, *tab));
            if (d as int) < tab.fr@.len() && tab.fr@[d as int] { assert(lfree(*m, *b, d as nat)); }
        }
        let e = match tgt {
            Some(j) => if fo {
                (k < usize::MAX && kbx(t, &kx.k, off, j, k + 1)) || (kbx(t, &kx.k, off, i, d) && !bit(&tab.fr, d) && !x_lef(m, b, y, tm))
            } else { kc && !x_lef(m, b, y, tm) },
            None => kc && !x_lef(m, b, y, tm),
        };
        bk.push(e);
        k += 1;
    }
    x_kwrite(m, b, t, kx, off, i, dest, Ghost(sv), v, ch)?;
    let ghost k1 = *kx;
    if let Some(j) = tgt {
        if tabs[j].has_body {
            proof { assert(tab_ok(*m, pol, *tp, j as nat, tabs@[j as int])); }
            k_fwd(Ghost(*m), Ghost(*tp), Ghost(*b), Ghost(kv), t, kx, off, i, j, Ghost(args@), &av, ch)?;
        }
    }
    let ghost k2 = *kx;
    k_args_back(Ghost(*m), Ghost(pol), Ghost(*tp), Ghost(o@), Ghost(*b), Ghost(kv), &tab.fr, t, kx, off, i, Ghost(*func), args, Ghost(*dest), &bk, ch)?;
    // a changed table is read again in the next round, which adds the addresses
    if *ch { return Ok(()); }
    let ghost k3 = *kx;
    proof {
        assert(kxe(k0, k1) && kxe(k1, k2) && kxe(k2, k3));
        assert(kview(*kx, off@) == kv);
        assert(kview(k1, off@) == kv);
        assert forall|l: int| 0 <= l < tab.fr@.len() && #[trigger] tab.fr@[l] implies lfree(*m, *b, l as nat) by {}
    }
    kl_call_pass(m, Ghost(pol), tp, tabs, off, i, b, Ghost(*func), args, dest, tgt, &tab.fr, t, Ghost(o@), kx, cx, c, kc, &av, ch)?;
    proof {
        if !*ch {
            assert(kxe(k3, *kx));
            assert(kview(*kx, off@) == kv);
            assert(k_call_in(*m, pol, *tp, tv, o@, kv, cx, c, i as nat, *b, *func, args@, *dest));
        }
    }
    Ok(())
}

/// The drop rule at one drop of fn `i`.
fn k_drop_pass(Ghost(m): Ghost<MirCrate>, Ghost(pol): Ghost<Policy>, Ghost(tp): Ghost<TPol>, tabs: &Vec<FnTab>, off: &Vec<usize>, i: usize,
    Ghost(b): Ghost<Body>, place: &Place, d: Option<Option<usize>>, t: &Vec<bool>, kx: &mut KX, cx: bool, ch: &mut bool) -> (r: Result<(), ()>)
    requires tabs_ok(m, pol, tp, tabs@, off@, t@.len()), i < tabs@.len(), kx_ok(t@, off@, *old(kx)),
        match d { Some(x) => drop_target(m, b, *place) == Some(on(x)), None => drop_target(m, b, *place) is None },
        d matches Some(Some(x)) ==> x < tabs@.len(),
    ensures mk_post(t@, off@, *old(kx), *final(kx), *old(ch), *final(ch)),
        r is Ok && !*final(ch) ==> k_drop(m, tview(t@, off@), kview(*final(kx), off@), cx, i as nat, b, *place),
{
    let ghost k0 = *kx;
    if let Some(Some(g)) = d {
        proof { assert(tab_ok(m, pol, tp, g as nat, tabs@[g as int])); }
        if tabs[g].has_body {
            let l = x_kld(t, kx, off, i, place);
            let kk = kbx(t, &kx.k, off, i, place.local);
            let n = x_nd(&place.projection);
            let a = l || x_kl(t, kx, off, i, place.local, n);
            let e = l || x_klu1(t, kx, off, i, place.local, n);
            if l { mk(t, &mut kx.o, off, g, 1, ch)?; }
            let ghost k1 = *kx;
            x_klv(t, kx, off, g, cx, 1, 0, l, a, e, ch)?;
            let ghost k2 = *kx;
            if kk || l { mk(t, &mut kx.k, off, g, 1, ch)?; }
            proof { if !*ch { assert(kxe(k0, k1) && kxe(k1, k2) && kxe(k2, *kx)); assert(kview(*kx, off@) == kview(k0, off@)); } }
        }
    }
    Ok(())
}

// ------------------------------------------------------------------ fns

/// The rule of one statement of fn `i`.
fn k_stmt_pass(m: &MirCrate, tp: &TPol, b: &Body, fr: &Vec<bool>, t: &Vec<bool>, kx: &mut KX, off: &Vec<usize>, i: usize,
    s: &Statement, tm: &mut TyM, ch: &mut bool) -> (r: Result<(), ()>)
    requires rpre(t@, off@, *old(kx), i), tym_ok(*m, *old(tm)), forall|l: int| 0 <= l < fr@.len() && #[trigger] fr@[l] ==> lfree(*m, *b, l as nat),
    ensures mk_post(t@, off@, *old(kx), *final(kx), *old(ch), *final(ch)), tym_ok(*m, *final(tm)),
        r is Ok && !*final(ch) ==> k_stmt(*m, *tp, tview(t@, off@), kview(*final(kx), off@), i as nat, *b, *s),
{
    match &s.kind {
        StatementKind::Assign(p, rv) => k_assign_pass(m, tp, b, fr, t, kx, off, i, p, rv, tm, ch),
        StatementKind::SetDiscriminant { place, variant_index: _ } => x_kwrite(m, b, t, kx, off, i, place, Ghost(kall(false)), xall(false), ch),
        StatementKind::Intrinsic(NonDivergingIntrinsic::CopyNonOverlapping(c)) => {
            let ghost k0 = *kx;
            k_cno_pass(Ghost(*m), Ghost(*b), fr, t, kx, off, i, c, ch)?;
            let ghost k1 = *kx;
            kl_cno_pass(m, tp, b, fr, t, kx, off, i, c, tm, ch)?;
            proof { if !*ch { assert(kxe(k0, k1) && kxe(k1, *kx)); assert(kview(*kx, off@) == kview(k1, off@)); } }
            Ok(())
        },
        _ => Ok(()),
    }
}

/// One pass over fn `i`'s blocks, in context `cx`.
fn k_fn_pass(m: &MirCrate, Ghost(pol): Ghost<Policy>, tp: &TPol, tabs: &Vec<FnTab>, off: &Vec<usize>, i: usize, b: &Body,
    t: &Vec<bool>, o: &Vec<bool>, kx: &mut KX, cx: bool, tm: &mut TyM, ch: &mut bool) -> (r: Result<(), ()>)
    requires tabs_ok(*m, pol, *tp, tabs@, off@, t@.len()), i < tabs@.len(), tabs@[i as int].analysed, inst_body(*m, i as nat) == Some(*b),
        o@.len() == tabs@.len(), kx_ok(t@, off@, *old(kx)), tym_ok(*m, *old(tm)),
    ensures mk_post(t@, off@, *old(kx), *final(kx), *old(ch), *final(ch)), tym_ok(*m, *final(tm)),
        r is Ok && !*final(ch) ==> k_fn(*m, pol, *tp, tview(t@, off@), o@, kview(*final(kx), off@), cx, i as nat, *b),
{
    let tab = &tabs[i];
    proof { assert(tab_ok(*m, pol, *tp, i as nat, *tab)); }
    let ghost k0 = *kx;
    let ghost tv = tview(t@, off@);
    let mut bb: usize = 0;
    while bb < b.blocks.len()
        invariant bb <= b.blocks@.len(), tabs_ok(*m, pol, *tp, tabs@, off@, t@.len()), i < tabs@.len(), *tab == tabs@[i as int],
            tab_ok(*m, pol, *tp, i as nat, *tab), inst_body(*m, i as nat) == Some(*b), o@.len() == tabs@.len(), tabs@[i as int].analysed,
            kx_ok(t@, off@, *kx), tym_ok(*m, *tm), tv == tview(t@, off@), kx_ok(t@, off@, k0),
            *old(ch) ==> *ch, !*ch ==> kxe(k0, *kx), kxe(k0, *old(kx)),
            !*ch ==> forall|x: int, k: int| 0 <= x < bb && 0 <= k < b.blocks@[x].statements@.len()
                ==> k_stmt(*m, *tp, tv, kview(*kx, off@), i as nat, *b, #[trigger] b.blocks@[x].statements@[k]),
            !*ch ==> forall|x: int| 0 <= x < bb ==> k_term(*m, pol, *tp, tv, o@, kview(*kx, off@), cx, i as nat, *b, #[trigger] b.blocks@[x].terminator.kind),
        decreases b.blocks.len() - bb,
    {
        let ss = &b.blocks[bb].statements;
        let mut k: usize = 0;
        while k < ss.len()
            invariant k <= ss@.len(), bb < b.blocks@.len(), *ss == b.blocks@[bb as int].statements,
                tabs_ok(*m, pol, *tp, tabs@, off@, t@.len()), i < tabs@.len(), *tab == tabs@[i as int],
                tab_ok(*m, pol, *tp, i as nat, *tab), inst_body(*m, i as nat) == Some(*b), o@.len() == tabs@.len(), tabs@[i as int].analysed,
                kx_ok(t@, off@, *kx), tym_ok(*m, *tm), tv == tview(t@, off@), kx_ok(t@, off@, k0),
                *old(ch) ==> *ch, !*ch ==> kxe(k0, *kx), kxe(k0, *old(kx)),
                !*ch ==> forall|x: int, kk: int| 0 <= x < bb && 0 <= kk < b.blocks@[x].statements@.len()
                    ==> k_stmt(*m, *tp, tv, kview(*kx, off@), i as nat, *b, #[trigger] b.blocks@[x].statements@[kk]),
                !*ch ==> forall|x: int| 0 <= x < bb ==> k_term(*m, pol, *tp, tv, o@, kview(*kx, off@), cx, i as nat, *b, #[trigger] b.blocks@[x].terminator.kind),
                !*ch ==> forall|q: int| 0 <= q < k ==> k_stmt(*m, *tp, tv, kview(*kx, off@), i as nat, *b, #[trigger] ss@[q]),
            decreases ss.len() - k,
        {
            let ghost ka = *kx;
            k_stmt_pass(m, tp, b, &tab.fr, t, kx, off, i, &ss[k], tm, ch)?;
            proof { if !*ch { assert(kview(*kx, off@) == kview(ka, off@)); } }
            k += 1;
        }
        proof { assert(tgt_ok(*m, *b, b.blocks@[bb as int].terminator.kind, tab.tg@[bb as int])); }
        let ghost ka = *kx;
        match &b.blocks[bb].terminator.kind {
            TerminatorKind::Call { func, args, destination, .. } => {
                let (cal, tgt) = match &tab.tg[bb] { Tgt::Call { cal, tgt } => (*cal, *tgt), _ => { proof { assert(false); } (None, None) } };
                k_call_pass(m, Ghost(pol), tp, tabs, off, i, b, func, args, destination, cal, tgt, t, o, kx, cx, tm, ch)?;
            },
            TerminatorKind::Drop { place, .. } => {
                let d = match &tab.tg[bb] { Tgt::Drop { d } => *d, _ => { proof { assert(false); } None } };
                k_drop_pass(Ghost(*m), Ghost(pol), Ghost(*tp), tabs, off, i, Ghost(*b), place, d, t, kx, cx, ch)?;
            },
            _ => {},
        }
        proof { if !*ch { assert(kview(*kx, off@) == kview(ka, off@)); } }
        bb += 1;
    }
    Ok(())
}

/// Every source local of fn `i` takes every bit.
fn k_src_pass(Ghost(m): Ghost<MirCrate>, Ghost(pol): Ghost<Policy>, Ghost(tp): Ghost<TPol>, tabs: &Vec<FnTab>, off: &Vec<usize>, i: usize,
    t: &Vec<bool>, kx: &mut KX, ch: &mut bool) -> (r: Result<(), ()>)
    requires tabs_ok(m, pol, tp, tabs@, off@, t@.len()), i < tabs@.len(), kx_ok(t@, off@, *old(kx)),
    ensures mk_post(t@, off@, *old(kx), *final(kx), *old(ch), *final(ch)),
        r is Ok && !*final(ch) ==> forall|l: nat| #[trigger] src_node(m, tp, i as nat, l)
            ==> ksrc(tview(t@, off@), kview(*final(kx), off@), i as nat, l),
{
    let tab = &tabs[i];
    proof { assert(tab_ok(m, pol, tp, i as nat, *tab)); }
    let ghost k0 = *kx;
    let ghost tv = tview(t@, off@);
    let mut l: usize = 0;
    while l < tab.nloc
        invariant l <= tab.nloc, tabs_ok(m, pol, tp, tabs@, off@, t@.len()), i < tabs@.len(), *tab == tabs@[i as int], tab_ok(m, pol, tp, i as nat, *tab),
            kx_ok(t@, off@, *kx), tv == tview(t@, off@), kx_ok(t@, off@, k0), *old(ch) ==> *ch, !*ch ==> kxe(k0, *kx), kxe(k0, *old(kx)),
            !*ch ==> forall|q: nat| q < l && #[trigger] src_node(m, tp, i as nat, q)
                ==> ksrc(tv, kview(*kx, off@), i as nat, q),
        decreases tab.nloc - l,
    {
        if tab.sn[l] {
            let ghost ka = *kx;
            mk(t, &mut kx.o, off, i, l, ch)?;
            let ghost kb1 = *kx;
            mk(t, &mut kx.k, off, i, l, ch)?;
            let ghost kc = *kx;
            x_klv(t, kx, off, i, false, l, 0, true, true, true, ch)?;
            let ghost kd = *kx;
            x_klv(t, kx, off, i, true, l, 0, true, true, true, ch)?;
            proof { if !*ch { assert(kxe(ka, kb1) && kxe(kb1, kc) && kxe(kc, kd) && kxe(kd, *kx)); assert(kview(*kx, off@) == kview(ka, off@)); } }
        }
        l += 1;
    }
    Ok(())
}

/// A fn with no tainted local is closed, whatever the tables: its rules' targets in it need no bit, and its rules into
/// other fns read only its tainted locals.
pub proof fn lemma_k_fn_untainted(m: MirCrate, pol: Policy, tp: TPol, t: Seq<Seq<bool>>, o: Seq<bool>, kt: KTabs, cx: bool, i: nat, b: Body)
    requires forall|l: int| !#[trigger] in_t(t, i as int, l),
    ensures k_fn(m, pol, tp, t, o, kt, cx, i, b),
{
    assert forall|bb: int| 0 <= bb < b.blocks@.len() implies k_term(m, pol, tp, t, o, kt, cx, i, b, #[trigger] b.blocks@[bb].terminator.kind) by {
        match b.blocks@[bb].terminator.kind {
            TerminatorKind::Call { func, args, destination, .. } => {
                match call_target(m, func, args@.len()) {
                    Some(j) => {
                        assert forall|k: int| 0 <= k < args@.len() implies !(#[trigger] kop(m, tp, b, t, kt, i, args@[k])).0
                            && !kop(m, tp, b, t, kt, i, args@[k]).1 && !kop(m, tp, b, t, kt, i, args@[k]).2 by {
                            lemma_kop_t(m, tp, b, t, kt, i, args@[k]);
                        }
                    },
                    None => {},
                }
            },
            _ => {},
        }
    }
}

/// The kinds over one dump: passes over every analysed fn holding a tainted local, and every fn's sources, until one
/// changes nothing.
pub fn kind_reach(m: &MirCrate, Ghost(pol): Ghost<Policy>, tp: &TPol, tabs: &Vec<FnTab>, off: &Vec<usize>, t: &Vec<bool>, o: &Vec<bool>)
    -> (r: Result<KX, Vec<u8>>)
    requires tabs_ok(*m, pol, *tp, tabs@, off@, t@.len()), o@.len() == tabs@.len(),
    ensures r matches Ok(kx) ==> kx_ok(t@, off@, kx) && k_closed(*m, pol, *tp, tview(t@, off@), o@, kview(kx, off@)),
{
    let n = tabs.len();
    let tl = t.len();
    let mut kx = KX { o: Vec::new(), p: Vec::new(), k: Vec::new(), p1: Vec::new(), p2: Vec::new(), q: Vec::new(), q1: Vec::new(), q2: Vec::new() };
    let mut q: usize = 0;
    while q < tl
        invariant q <= tl, tl == t@.len(), kx.o@.len() == q, kx.p@.len() == q, kx.k@.len() == q,
            kx.p1@.len() == q, kx.p2@.len() == q, kx.q@.len() == q, kx.q1@.len() == q, kx.q2@.len() == q,
        decreases tl - q,
    {
        kx.o.push(false);
        kx.p.push(false);
        kx.k.push(false);
        kx.p1.push(false);
        kx.p2.push(false);
        kx.q.push(false);
        kx.q1.push(false);
        kx.q2.push(false);
        q += 1;
    }
    let mut tm = tym_new(m);
    let ghost tv = tview(t@, off@);
    // every changing round sets a bit
    let limit = if tl < (usize::MAX - 2) / 8 { 8 * tl + 2 } else { usize::MAX };
    let mut done = false;
    let mut rounds: usize = 0;
    while !done && rounds < limit
        invariant n == tabs@.len(), tabs_ok(*m, pol, *tp, tabs@, off@, t@.len()), o@.len() == tabs@.len(), kx_ok(t@, off@, kx),
            tym_ok(*m, tm), tv == tview(t@, off@),
            done ==> k_closed(*m, pol, *tp, tv, o@, kview(kx, off@)),
        decreases limit - rounds,
    {
        let mut ch = false;
        let mut i: usize = 0;
        while i < n
            invariant i <= n, n == tabs@.len(), tabs_ok(*m, pol, *tp, tabs@, off@, t@.len()), o@.len() == tabs@.len(), kx_ok(t@, off@, kx),
                tym_ok(*m, tm), tv == tview(t@, off@),
                !ch ==> forall|ii: nat, l: nat| ii < i && #[trigger] src_node(*m, *tp, ii, l)
                    ==> ksrc(tv, kview(kx, off@), ii, l),
                !ch ==> forall|ii: nat| ii < i && #[trigger] analysed(*m, pol, ii) 
                    ==> k_fn(*m, pol, *tp, tv, o@, kview(kx, off@), false, ii, inst_body(*m, ii)->Some_0)
                        && k_fn(*m, pol, *tp, tv, o@, sw(kview(kx, off@)), true, ii, inst_body(*m, ii)->Some_0),
            decreases n - i,
        {
            proof { assert(tab_ok(*m, pol, *tp, i as nat, tabs@[i as int])); }
            let ghost k0 = kx;
            if k_src_pass(Ghost(*m), Ghost(pol), Ghost(*tp), tabs, off, i, t, &mut kx, &mut ch).is_err() {
                return Err(crate::pipeline::cat(b"taint: a kind rule needs a local outside its fn's locals", b""));
            }
            let ghost k1 = kx;
            if tabs[i].analysed {
                let b = match x_inst_body(m, i) { Some(b) => b, None => { proof { assert(false); } return Err(Vec::new()); } };
                if crate::taint_vd::any_node(t, off, i) {
                    if k_fn_pass(m, Ghost(pol), tp, tabs, off, i, b, t, o, &mut kx, false, &mut tm, &mut ch).is_err() {
                        return Err(crate::pipeline::cat(b"taint: a kind rule needs a local outside its fn's locals", b""));
                    }
                    let ghost k2 = kx;
                    let mut ky = x_sw(kx);
                    let ghost k3 = ky;
                    if k_fn_pass(m, Ghost(pol), tp, tabs, off, i, b, t, o, &mut ky, true, &mut tm, &mut ch).is_err() {
                        return Err(crate::pipeline::cat(b"taint: a kind rule needs a local outside its fn's locals", b""));
                    }
                    kx = x_sw(ky);
                    proof {
                        if !ch {
                            assert(kxe(k3, ky) && kxe(k2, kx) && kxe(k1, k2));
                            assert(kview(ky, off@) == sw(kview(k2, off@)) && kview(kx, off@) == kview(k2, off@));
                        }
                    }
                } else {
                    proof {
                        lemma_k_fn_untainted(*m, pol, *tp, tv, o@, kview(kx, off@), false, i as nat, *b);
                        lemma_k_fn_untainted(*m, pol, *tp, tv, o@, sw(kview(kx, off@)), true, i as nat, *b);
                    }
                }
            }
            proof {
                if !ch {
                    assert(kxe(k0, k1) && kxe(k1, kx));
                    assert(kview(kx, off@) == kview(k0, off@));
                }
            }
            i += 1;
        }
        if !ch {
            done = true;
            proof {
                assert forall|ii: nat| ii < m.insts@.len() && #[trigger] analysed(*m, pol, ii)
                    implies k_fn(*m, pol, *tp, tv, o@, kview(kx, off@), false, ii, inst_body(*m, ii)->Some_0)
                        && k_fn(*m, pol, *tp, tv, o@, sw(kview(kx, off@)), true, ii, inst_body(*m, ii)->Some_0) by { assert(ii < n); }
                assert forall|ii: nat, l: nat| #[trigger] src_node(*m, *tp, ii, l)
                    implies ksrc(tv, kview(kx, off@), ii, l) by {
                    assert(ii < m.insts@.len());
                }
            }
        }
        rounds += 1;
    }
    if !done { return Err(crate::pipeline::cat(b"taint: the kinds did not settle", b"")); }
    Ok(kx)
}

} // verus!
