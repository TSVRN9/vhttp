//! The forwarder check's reader: `explore` runs a body on symbols (`fwd::block`) and returns its behaviour as a tree,
//! proved to be what every run does (`fwd::behaves`).
use crate::eval_const::e_const_val;
#[cfg(verus_keep_ghost)]
use crate::eval_tab::tabs_ok;
use crate::eval_tab::{tabs, Tabs};
use crate::fwd::*;
#[cfg(verus_keep_ghost)]
use crate::fwd_sym::*;
use crate::json::{bytes_eq, Json};
#[cfg(verus_keep_ghost)]
use crate::look::lemma_find;
use crate::look::{cp_ity, x_adt_row, x_alloc_mem, x_call_row, x_callee_of, x_inst_idx, x_int_ty, x_rigid};
use crate::lower::{x_op_ty, x_place_ty, x_proj_ty};
use crate::lower_const::x_ibytes;
use crate::lower_fn::succs;
use crate::mir::*;
use ctcore::syntax::IntTy as CTy;
#[cfg(verus_keep_ghost)]
use crate::sem::{ibytes, inst_body, int_ty, op_ty};
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ copies

pub fn cp(t: &Term) -> (r: Term)
    ensures r == *t,
    decreases t,
{
    match t {
        Term::Par(a) => Term::Par(*a),
        Term::Res(a) => Term::Res(*a),
        Term::Kept(a, b) => Term::Kept(*a, *b),
        Term::Num(a, b) => Term::Num(*a, *b),
        Term::Two(a, b, t) => Term::Two(*a, *b, *t),
        Term::Lit(a, t) => Term::Lit(*a, *t),
        Term::Fn(a, t) => Term::Fn(*a, *t),
        Term::Unit(a, t) => Term::Unit(*a, *t),
        Term::Tuple(a) => Term::Tuple(Box::new(cps(a))),
        Term::Array(a) => Term::Array(Box::new(cps(a))),
        Term::Adt(a, b, c) => Term::Adt(*a, *b, Box::new(cps(c))),
        Term::Fld(a, b) => Term::Fld(Box::new(cp(a)), *b),
        Term::As(a, b) => Term::As(Box::new(cp(a)), *b),
        Term::Elem(a, b) => Term::Elem(Box::new(cp(a)), *b),
        Term::Star(a) => Term::Star(Box::new(cp(a))),
        Term::Ref(a) => Term::Ref(Box::new(cp(a))),
        Term::Mut(a) => Term::Mut(Box::new(cp(a))),
        Term::MutAt(q, k, a) => Term::MutAt(*q, *k, Box::new(cp(a))),
        Term::RawAt(q, k, a) => Term::RawAt(*q, *k, Box::new(cp(a))),
        Term::RawMutAt(q, k, a) => Term::RawMutAt(*q, *k, Box::new(cp(a))),
        Term::Conv(a, f, b) => Term::Conv(Box::new(cp(a)), cp_ity(f), cp_ity(b)),
        Term::Cast(a, f) => Term::Cast(Box::new(cp(a)), *f),
        Term::Tag(a, b) => Term::Tag(Box::new(cp(a)), *b),
        Term::Meta(a) => Term::Meta(Box::new(cp(a))),
    }
}

pub fn cps(t: &Terms) -> (r: Terms)
    ensures r == *t,
    decreases t,
{
    match t { Terms::Nil => Terms::Nil, Terms::Cons(a, b) => Terms::Cons(Box::new(cp(a)), Box::new(cps(b))) }
}

fn x_nth(ts: &Terms, i: usize) -> (r: Option<Term>)
    ensures r == nth(*ts, i as nat),
    decreases ts,
{
    match ts { Terms::Nil => None, Terms::Cons(t, r) => if i == 0 { Some(cp(t)) } else { x_nth(r, i - 1) } }
}

fn x_far(t: &Term) -> (r: bool)
    ensures r == far(*t),
    decreases t,
{
    match t { Term::Star(_) => true, Term::Fld(b, _) => x_far(b), Term::As(b, _) => x_far(b), Term::Elem(b, _) => x_far(b), _ => false }
}

// ------------------------------------------------------------------ the state

pub struct StX { pub l: Vec<Option<Term>>, pub n: usize, pub lent: Vec<usize>, pub raws: Vec<usize>, pub over: bool, pub rets: Vec<Option<usize>> }

pub open spec fn sv(s: StX) -> St { St { l: s.l@, n: s.n as nat, lent: s.lent@, raws: s.raws@, over: s.over, rets: s.rets@ } }

fn cp_opt(t: &Option<Term>) -> (r: Option<Term>)
    ensures r == *t,
{
    match t { Some(x) => Some(cp(x)), None => None }
}

fn cp_st(s: &StX) -> (r: StX)
    ensures sv(r) == sv(*s),
{
    let mut l: Vec<Option<Term>> = Vec::new();
    let mut i: usize = 0;
    while i < s.l.len()
        invariant i <= s.l@.len(), l@ =~= s.l@.subrange(0, i as int),
        decreases s.l.len() - i,
    {
        l.push(cp_opt(&s.l[i]));
        i += 1;
    }
    proof { assert(l@ =~= s.l@); }
    StX { l, n: s.n, lent: cp_ix(&s.lent), raws: cp_ix(&s.raws), over: s.over, rets: cp_rets(&s.rets) }
}

fn cp_rets(v: &Vec<Option<usize>>) -> (r: Vec<Option<usize>>)
    ensures r@ == v@,
{
    let mut r: Vec<Option<usize>> = Vec::new();
    let mut i: usize = 0;
    while i < v.len()
        invariant i <= v@.len(), r@ =~= v@.subrange(0, i as int),
        decreases v.len() - i,
    {
        r.push(v[i]);
        i += 1;
    }
    proof { assert(r@ =~= v@); }
    r
}

fn cp_ix(v: &Vec<usize>) -> (r: Vec<usize>)
    ensures r@ == v@,
{
    let mut r: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < v.len()
        invariant i <= v@.len(), r@ =~= v@.subrange(0, i as int),
        decreases v.len() - i,
    {
        r.push(v[i]);
        i += 1;
    }
    proof { assert(r@ =~= v@); }
    r
}

fn is_raw(s: &StX, l: usize) -> (r: bool)
    ensures r == s.raws@.contains(l),
{
    let mut i: usize = 0;
    while i < s.raws.len()
        invariant i <= s.raws@.len(), forall|k: int| 0 <= k < i ==> s.raws@[k] != l,
        decreases s.raws.len() - i,
    {
        if s.raws[i] == l { return true; }
        i += 1;
    }
    false
}

fn x_write(s: &mut StX, l: usize, t: Term) -> (r: bool)
    ensures r ==> write(sv(*old(s)), l, t) == Some(sv(*final(s))),
{
    if l < s.l.len() && !is_raw(s, l) { s.l.set(l, Some(t)); true } else { false }
}

// ------------------------------------------------------------------ constants

fn x_all_set(bs: &Vec<Option<u8>>) -> (r: bool)
    ensures r == all_set(bs@),
{
    let mut i: usize = 0;
    while i < bs.len()
        invariant i <= bs@.len(), forall|k: int| 0 <= k < i ==> (#[trigger] bs@[k]) is Some,
        decreases bs.len() - i,
    {
        if bs[i].is_none() { return false; }
        i += 1;
    }
    true
}

pub proof fn lemma_le_bound(bs: Seq<Option<u8>>)
    ensures bs.len() <= 8 ==> le(bs) < vstd::arithmetic::power2::pow2(8 * bs.len()),
    decreases bs.len(),
{
    if bs.len() == 0 { vstd::arithmetic::power2::lemma2_to64(); }
    else if bs.len() <= 8 {
        lemma_le_bound(bs.drop_first());
        let k = (8 * (bs.len() - 1)) as nat;
        vstd::arithmetic::power2::lemma2_to64();
        vstd::arithmetic::power2::lemma_pow2_adds(8, k);
        assert(256 * le(bs.drop_first()) + 256 <= 256 * vstd::arithmetic::power2::pow2(k)) by (nonlinear_arith)
            requires le(bs.drop_first()) + 1 <= vstd::arithmetic::power2::pow2(k);
    }
}

/// The number of the bytes `a..b`.
fn x_le(bs: &Vec<Option<u8>>, a: usize, b: usize) -> (r: u64)
    requires a <= b <= bs@.len(), b - a <= 8, all_set(bs@),
    ensures r as nat == le(bs@.subrange(a as int, b as int)),
    decreases b - a,
{
    let ghost s = bs@.subrange(a as int, b as int);
    if a == b { return 0; }
    let r = x_le(bs, a + 1, b);
    proof {
        assert(s.drop_first() =~= bs@.subrange(a + 1, b as int));
        lemma_le_bound(s);
        vstd::arithmetic::power2::lemma2_to64();
        vstd::arithmetic::power2::lemma2_to64_rest();
        if b - a < 8 { vstd::arithmetic::power2::lemma_pow2_strictly_increases((8 * (b - a)) as nat, 64); }
        assert(s[0] == bs@[a as int]);
    }
    match bs[a] { Some(x) => x as u64 + 256 * r, None => 0 }
}

fn x_lit(m: &MirCrate, a: &Allocation, t: Ty) -> (r: Option<Term>)
    ensures r is Some ==> r == lit(*m, *a, t),
{
    let bs = &a.bytes;
    if !(a.provenance.ptrs.len() == 1 && a.provenance.ptrs[0].0 == 0 && (bs.len() == 8 || bs.len() == 16) && x_all_set(bs)) { return None; }
    if x_le(bs, 0, 8) != 0 { return None; }
    let id = a.provenance.ptrs[0].1;
    match x_alloc_mem(m, id) {
        Some(x) => {
            if x.provenance.ptrs.len() == 0 && x_all_set(&x.bytes) && (bs.len() == 8 || x_le(bs, 8, 16) == x.bytes.len() as u64) {
                Some(Term::Lit(id, t))
            } else { None }
        },
        None => None,
    }
}

fn x_item(m: &MirCrate, t: Ty) -> (r: Option<usize>)
    ensures r matches Some(i) ==> item(*m, t) == Some(i as nat) && i < m.insts@.len(),
{
    match x_rigid(m, t) {
        Some(RigidTy::FnDef(_, _)) => match x_call_row(m, t) {
            Some(k) => match m.calls[k].resolved { Some(i) => match x_inst_idx(m, i) { Some(j) => if x_still(m, j) { Some(j) } else { None }, None => None }, None => None },
            None => None,
        },
        _ => None,
    }
}

fn x_still(m: &MirCrate, j: usize) -> (r: bool)
    ensures r == still(*m, j as nat),
{
    j < m.insts.len() && !matches!(m.insts[j].kind, InstanceKind::Virtual { .. })
}

fn x_adt_idx(m: &MirCrate, t: Ty) -> (r: Option<usize>)
    ensures r matches Some(i) ==> adt_idx(*m, t) == Some(i as nat),
{
    let mut i: usize = 0;
    while i < m.adts.len()
        invariant i <= m.adts@.len(), forall|l: int| 0 <= l < i ==> (#[trigger] m.adts@[l]).ty != t,
        decreases m.adts.len() - i,
    {
        if m.adts[i].ty == t {
            proof { lemma_find(m.adts@, |r: Adt| r.ty == t, i as nat); }
            return Some(i);
        }
        i += 1;
    }
    None
}

fn int_of_size(m: &MirCrate, t: Ty, n: usize) -> (r: bool)
    ensures r == (int_ty(*m, t) matches Some(it) && ibytes(it) == n),
{
    match x_int_ty(m, t) { Some(it) => x_ibytes(&it) == n, None => false }
}

fn x_konst(m: &MirCrate, c: &MirConst) -> (r: Option<Term>)
    ensures r is Some ==> r == konst(*m, *c),
{
    match &c.kind {
        ConstantKind::ZeroSized => match x_rigid(m, c.ty) {
            Some(RigidTy::FnDef(_, _)) => match x_item(m, c.ty) { Some(i) => Some(Term::Fn(i, c.ty)), None => None },
            Some(RigidTy::Adt(_, _)) => match x_adt_idx(m, c.ty) { Some(a) => Some(Term::Unit(a, c.ty)), None => None },
            _ => None,
        },
        ConstantKind::Allocated(a) => {
            if a.provenance.ptrs.len() > 0 { return x_lit(m, a, c.ty); }
            let n = a.bytes.len();
            if 1 <= n && n <= 8 && x_all_set(&a.bytes) && int_of_size(m, c.ty, n) {
                proof { assert(a.bytes@.subrange(0, n as int) =~= a.bytes@); }
                Some(Term::Num(n, x_le(&a.bytes, 0, n)))
            } else if n == 16 && x_all_set(&a.bytes) {
                Some(Term::Two(x_le(&a.bytes, 0, 8), x_le(&a.bytes, 8, 16), c.ty))
            } else { None }
        },
        _ => None,
    }
}

// ------------------------------------------------------------------ places and operands

fn x_proj(t: Term, e: &ProjectionElem, addr: bool) -> (r: Option<Term>)
    ensures r is Some ==> r == proj(t, *e, addr),
{
    match e {
        ProjectionElem::Deref => {
            if x_far(&t) { return None; }
            match t { Term::Ref(x) => Some(*x), t => if addr { Some(Term::Star(Box::new(t))) } else { None } }
        },
        ProjectionElem::Field(i, _) => match &t {
            Term::Tuple(ts) => x_nth(ts, *i),
            Term::Adt(_, _, ts) => x_nth(ts, *i),
            _ => Some(Term::Fld(Box::new(t), *i)),
        },
        ProjectionElem::Downcast(v) => match &t {
            Term::Adt(_, x, _) => if *x == *v { Some(t) } else { None },
            _ => Some(Term::As(Box::new(t), *v)),
        },
        ProjectionElem::ConstantIndex { offset, from_end, .. } => {
            if *from_end || *offset > 0xffff_ffff { return None; }
            match &t { Term::Array(ts) => x_nth(ts, *offset as usize), _ => Some(Term::Elem(Box::new(t), *offset as usize)) }
        },
        _ => None,
    }
}

fn x_along(t: Term, ps: &Vec<ProjectionElem>, k: usize, addr: bool) -> (r: Option<Term>)
    requires k <= ps@.len(),
    ensures r is Some ==> r == along(t, ps@, k as nat, addr),
    decreases ps@.len() - k,
{
    if k >= ps.len() { Some(t) } else { match x_proj(t, &ps[k], addr) { Some(u) => x_along(u, ps, k + 1, addr), None => None } }
}

fn x_place(s: &StX, p: &Place, addr: bool) -> (r: Option<Term>)
    ensures r is Some ==> r == place(sv(*s), *p, addr),
{
    if p.local < s.l.len() { match &s.l[p.local] { Some(t) => x_along(cp(t), &p.projection, 0, addr), None => None } } else { None }
}

fn x_read(s: &StX, p: &Place) -> (r: Option<Term>)
    ensures r is Some ==> r == read(sv(*s), *p),
{
    match x_place(s, p, false) { Some(t) => if x_far(&t) { None } else { Some(t) }, None => None }
}

fn x_operand(m: &MirCrate, s: &StX, o: &Operand) -> (r: Option<Term>)
    ensures r is Some ==> r == operand(*m, sv(*s), *o),
{
    match o { Operand::Copy(p) => x_read(s, p), Operand::Move(p) => x_read(s, p), Operand::Constant(c) => x_konst(m, &c.const_), _ => None }
}

fn x_operands(m: &MirCrate, s: &StX, os: &Vec<Operand>, k: usize) -> (r: Option<Terms>)
    requires k <= os@.len(),
    ensures r is Some ==> r == operands(*m, sv(*s), os@, k as nat),
    decreases os@.len() - k,
{
    if k >= os.len() { return Some(Terms::Nil); }
    match x_operand(m, s, &os[k]) {
        Some(t) => match x_operands(m, s, os, k + 1) { Some(r) => Some(Terms::Cons(Box::new(t), Box::new(r))), None => None },
        None => None,
    }
}

// ------------------------------------------------------------------ statements

/// Lends local `l`; its number.
fn x_lend(s: &mut StX, l: usize) -> (q: usize)
    ensures (q, sv(*final(s))) == lend(sv(*old(s)), l),
{
    let mut k: usize = 0;
    while k < s.lent.len()
        invariant k <= s.lent@.len(), *s == *old(s), lent_at(s.lent@, l, 0) == lent_at(s.lent@, l, k as nat),
        decreases s.lent.len() - k,
    {
        if s.lent[k] == l { return k; }
        k += 1;
    }
    s.lent.push(l);
    k
}

fn x_borrow(s: &mut StX, k: &BorrowKind, p: &Place) -> (r: Option<Term>)
    ensures r matches Some(x) ==> borrow(sv(*old(s)), *k, *p) == Some((sv(*final(s)), x)),
{
    let x = match x_place(s, p, true) { Some(x) => x, None => { return None; } };
    match k {
        BorrowKind::Shared => Some(Term::Ref(Box::new(x))),
        BorrowKind::Mut { .. } => {
            if p.projection.len() == 0 { if s.lent.len() >= 1000 { return None; } let n = s.n; Some(Term::MutAt(x_lend(s, p.local), n, Box::new(x))) }
            else if x_far(&x) { Some(Term::Mut(Box::new(x))) } else { None }
        },
        _ => None,
    }
}

fn x_raw(s: &mut StX, k: &Json, p: &Place) -> (r: Option<Term>)
    ensures r matches Some(x) ==> raw(sv(*old(s)), *k, *p) == Some((sv(*final(s)), x)),
{
    let x = match x_read(s, p) { Some(x) => x, None => { return None; } };
    if p.projection.len() != 0 || s.lent.len() >= 1000 { return None; }
    let n = s.n;
    match k {
        Json::Str(w) => {
            proof { assert(b"Mut"@.len() != b"Const"@.len()); }
            if bytes_eq(w.as_slice(), b"Const") {
                let q = x_lend(s, p.local);
                s.raws.push(p.local);
                Some(Term::RawAt(q, n, Box::new(x)))
            } else if bytes_eq(w.as_slice(), b"Mut") {
                let q = x_lend(s, p.local);
                s.raws.push(p.local);
                Some(Term::RawMutAt(q, n, Box::new(x)))
            } else { None }
        },
        _ => None,
    }
}

/// Call `s.n` came back: what it may have written is unknown.
fn x_after(s: &mut StX)
    ensures sv(*final(s)) == (St { l: after(old(s).l@, old(s).lent@, old(s).lent@.len(), old(s).n as nat), ..sv(*old(s)) }),
{
    let mut k: usize = 0;
    let ghost l0 = s.l@;
    while k < s.lent.len()
        invariant k <= s.lent@.len(), s.l@ == after(l0, s.lent@, k as nat, s.n as nat), sv(*s) == (St { l: s.l@, ..sv(*old(s)) }),
        decreases s.lent.len() - k,
    {
        let l = s.lent[k];
        let n = s.n;
        if l < s.l.len() { s.l.set(l, Some(Term::Kept(k, n))); }
        proof { assert(s.l@ =~= after(l0, s.lent@, (k + 1) as nat, s.n as nat)); }
        k += 1;
    }
}

fn x_to_slice(m: &MirCrate, from: Option<Ty>, to: Ty) -> (r: bool)
    ensures r == to_slice(*m, from, to),
{
    let f = match from { Some(f) => f, None => { return false; } };
    match (x_rigid(m, f), x_rigid(m, to)) {
        (Some(RigidTy::Ref(_, p, _)), Some(RigidTy::Ref(_, q, _))) => match (x_rigid(m, *p), x_rigid(m, *q)) {
            (Some(RigidTy::Array(_, _)), Some(RigidTy::Slice(_))) => true,
            _ => false,
        },
        _ => false,
    }
}

fn x_gather(m: &MirCrate, k: &AggregateKind, ts: Terms, t: Ty) -> (r: Option<Term>)
    ensures r is Some ==> r == gather(*m, *k, ts, t),
{
    match k {
        AggregateKind::Tuple => Some(Term::Tuple(Box::new(ts))),
        AggregateKind::Array(_) => Some(Term::Array(Box::new(ts))),
        AggregateKind::Adt(_, v, _, _, None) => match x_adt_idx(m, t) { Some(a) => Some(Term::Adt(a, *v, Box::new(ts))), None => None },
        _ => None,
    }
}

fn x_rvalue(m: &MirCrate, b: &Body, s: &mut StX, rv: &Rvalue, t: Ty) -> (r: Option<Term>)
    ensures r matches Some(x) ==> rvalue(*m, *b, sv(*old(s)), *rv, t) == Some((sv(*final(s)), x)),
{
    match rv {
        Rvalue::Use(o, _) => x_operand(m, s, o),
        Rvalue::CopyForDeref(p) => x_read(s, p),
        Rvalue::Cast(k, o, to) => {
            if let CastKind::IntToInt = k {
                let x = match x_operand(m, s, o) { Some(x) => x, None => { return None; } };
                let f = match x_op_ty(m, b, o) { Some(f) => f, None => { return None; } };
                return match (x_int_ty(m, f), x_int_ty(m, *to)) {
                    (Some(f), Some(t)) => Some(Term::Conv(Box::new(x), f, t)),
                    _ => None,
                };
            }
            let ok = match k {
                CastKind::PointerCoercion(PointerCoercion::Unsize) => x_to_slice(m, x_op_ty(m, b, o), *to),
                _ => false,
            };
            if !ok { return None; }
            match (x_operand(m, s, o), x_op_ty(m, b, o)) { (Some(x), Some(f)) => Some(Term::Cast(Box::new(x), f)), _ => None }
        },
        Rvalue::Aggregate(k, os) => {
            match x_operands(m, s, os, 0) { Some(ts) => x_gather(m, k, ts, t), None => None }
        },
        Rvalue::UnaryOp(UnOp::PtrMetadata, a) => match x_operand(m, s, a) { Some(x) => Some(Term::Meta(Box::new(x))), None => None },
        Rvalue::Discriminant(p) => {
            let x = match x_read(s, p) { Some(x) => x, None => { return None; } };
            let t = match x_place_ty(m, b, p) { Some(t) => t, None => { return None; } };
            match x_adt_idx(m, t) { Some(a) => Some(Term::Tag(Box::new(x), a)), None => None }
        },
        Rvalue::Ref(_, k, p) => x_borrow(s, k, p),
        Rvalue::AddressOf(k, p) => x_raw(s, k, p),
        _ => None,
    }
}

fn x_stmt(m: &MirCrate, b: &Body, s: &mut StX, k: &StatementKind) -> (r: bool)
    ensures r ==> stmt(*m, *b, sv(*old(s)), *k) == Some(sv(*final(s))),
{
    match k {
        StatementKind::Assign(p, rv) => {
            if p.projection.len() != 0 || p.local >= b.locals.len() { return false; }
            match x_rvalue(m, b, s, rv, b.locals[p.local].ty) { Some(x) => x_write(s, p.local, x), None => false }
        },
        StatementKind::StorageLive(l) => !is_raw(s, *l),
        StatementKind::StorageDead(l) => { if is_raw(s, *l) { s.over = true; } true },
        StatementKind::Nop => true,
        _ => false,
    }
}

fn x_stmts(m: &MirCrate, b: &Body, s: &mut StX, ss: &Vec<Statement>, k: usize) -> (r: bool)
    requires k <= ss@.len(),
    ensures r ==> stmts(*m, *b, sv(*old(s)), ss@, k as nat) == Some(sv(*final(s))),
    decreases ss@.len() - k,
{
    if k >= ss.len() { return true; }
    x_stmt(m, b, s, &ss[k].kind) && x_stmts(m, b, s, ss, k + 1)
}

// ------------------------------------------------------------------ blocks

fn x_plain(t: &Term) -> (r: bool)
    ensures r == plain(*t),
    decreases t,
{
    match t {
        Term::Par(_) | Term::Res(_) | Term::Kept(_, _) => true,
        Term::Fld(b, _) => x_plain(b),
        Term::As(b, _) => x_plain(b),
        Term::Elem(b, _) => x_plain(b),
        Term::Star(b) => x_plain(b),
        _ => false,
    }
}

fn x_loc_ty(b: &Body, l: usize) -> (r: Option<(Ty, Option<usize>)>)
    ensures r == loc_ty(*b, l),
{
    if l < b.locals.len() { Some((b.locals[l].ty, None)) } else { None }
}

fn x_part_ty(m: &MirCrate, t: Ty, v: Option<usize>, i: usize) -> (r: Option<Ty>)
    ensures r matches Some(f) ==> part_ty(*m, t, v, i) == Some(f),
{
    if let (Some(RigidTy::Tuple(us)), None) = (x_rigid(m, t), v) { return if i < us.len() { Some(us[i]) } else { None }; }
    let a = x_adt_idx(m, t)?;
    if a >= m.adts.len() { return None; }
    let k = match v { Some(k) => k, None => if matches!(m.adts[a].kind, AdtKind::Struct) { 0 } else { return None; } };
    let vs = &m.adts[a].variants;
    if k < vs.len() && i < vs[k].fields.len() { Some(vs[k].fields[i]) } else { None }
}

fn x_ty_of(m: &MirCrate, b: &Body, s: &StX, t: &Term) -> (r: Option<(Ty, Option<usize>)>)
    ensures r matches Some(u) ==> ty_of(*m, sn(*b, sv(*s)), *t) == Some(u),
    decreases t,
{
    match t {
        Term::Par(j) => x_loc_ty(b, *j),
        Term::Res(k) => if *k < s.rets.len() { match s.rets[*k] { Some(l) => x_loc_ty(b, l), None => None } } else { None },
        Term::Kept(q, _) => if *q < s.lent.len() { x_loc_ty(b, s.lent[*q]) } else { None },
        Term::Fld(c, i) => match x_ty_of(m, b, s, c) { Some((u, v)) => match x_part_ty(m, u, v, *i) { Some(f) => Some((f, None)), None => None }, None => None },
        Term::As(c, k) => match x_ty_of(m, b, s, c) { Some((u, None)) => Some((u, Some(*k))), _ => None },
        Term::Elem(c, _) => match x_ty_of(m, b, s, c) {
            Some((u, None)) => match x_rigid(m, u) { Some(RigidTy::Array(e, _)) => Some((*e, None)), Some(RigidTy::Slice(e)) => Some((*e, None)), _ => None },
            _ => None,
        },
        Term::Star(c) => match x_ty_of(m, b, s, c) { Some((u, None)) => match x_rigid(m, u) { Some(RigidTy::Ref(_, p, _)) => Some((*p, None)), _ => None }, _ => None },
        _ => None,
    }
}

fn x_is_int(m: &MirCrate, b: &Body, s: &StX, t: &Term, f: &CTy) -> (r: bool)
    ensures r ==> is_int(*m, sn(*b, sv(*s)), *t, *f),
{
    match x_ty_of(m, b, s, t) { Some((u, None)) => match x_int_ty(m, u) { Some(g) => ity_eq(&g, f), None => false }, _ => false }
}

fn x_is_adt(m: &MirCrate, b: &Body, s: &StX, t: &Term, a: usize) -> (r: bool)
    ensures r ==> is_adt(*m, sn(*b, sv(*s)), *t, a),
{
    match x_ty_of(m, b, s, t) { Some((u, None)) => match x_adt_idx(m, u) { Some(i) => i == a, None => false }, _ => false }
}

fn x_asked(m: &MirCrate, b: &Body, s: &StX, t: &Term) -> (r: bool)
    ensures r ==> asked(*m, sn(*b, sv(*s)), *t),
{
    match t {
        Term::Tag(c, a) => x_plain(c) && x_is_adt(m, b, s, c, *a),
        Term::Conv(c, f, _) => x_plain(c) && x_is_int(m, b, s, c, f),
        Term::Meta(c) => x_plain(c),
        t => x_plain(t),
    }
}

fn ity_eq(a: &CTy, b: &CTy) -> (r: bool)
    ensures r ==> *a == *b,
{
    match (a, b) {
        (CTy::U8, CTy::U8) | (CTy::U16, CTy::U16) | (CTy::U32, CTy::U32) | (CTy::U64, CTy::U64) | (CTy::U128, CTy::U128) | (CTy::Usize, CTy::Usize)
        | (CTy::I8, CTy::I8) | (CTy::I16, CTy::I16) | (CTy::I32, CTy::I32) | (CTy::I64, CTy::I64) | (CTy::I128, CTy::I128) | (CTy::Isize, CTy::Isize)
        | (CTy::Bool, CTy::Bool) => true,
        _ => false,
    }
}

fn x_shaped(m: &MirCrate, bd: &Body, s: &StX, t: &Term, ty: Ty) -> (r: bool)
    ensures r ==> shaped(*m, sn(*bd, sv(*s)), *t, ty),
    decreases t,
{
    match t {
        Term::Num(w, _) => int_of_size(m, ty, *w),
        Term::Two(_, _, c) => *c == ty,
        Term::Lit(_, c) => *c == ty,
        Term::Fn(_, c) => *c == ty,
        Term::Unit(_, c) => *c == ty,
        Term::Tuple(ts) => match x_rigid(m, ty) { Some(RigidTy::Tuple(us)) => x_shapes(m, bd, s, ts, us, 0), _ => false },
        Term::Array(ts) => match x_rigid(m, ty) { Some(RigidTy::Array(u, _)) => x_shaped_all(m, bd, s, ts, *u), _ => false },
        Term::Adt(a, k, ts) => match x_adt_idx(m, ty) {
            Some(i) => i == *a && i < m.adts.len() && *k < m.adts[i].variants.len() && x_shapes(m, bd, s, ts, &m.adts[i].variants[*k].fields, 0),
            None => false,
        },
        Term::Ref(b) => match x_rigid(m, ty) { Some(RigidTy::Ref(_, p, Mutability::Not)) => if x_far(b) { x_plain(b) } else { x_shaped(m, bd, s, b, *p) }, _ => false },
        Term::Mut(b) => match x_rigid(m, ty) { Some(RigidTy::Ref(_, _, Mutability::Mut)) => x_plain(b), _ => false },
        Term::MutAt(_, _, b) => match x_rigid(m, ty) { Some(RigidTy::Ref(_, p, Mutability::Mut)) => x_shaped(m, bd, s, b, *p), _ => false },
        Term::RawAt(_, _, b) => match x_rigid(m, ty) { Some(RigidTy::RawPtr(p, Mutability::Not)) => x_shaped(m, bd, s, b, *p), _ => false },
        Term::RawMutAt(_, _, b) => match x_rigid(m, ty) { Some(RigidTy::RawPtr(p, Mutability::Mut)) => x_shaped(m, bd, s, b, *p), _ => false },
        Term::Cast(b, f) => x_to_slice(m, Some(*f), ty) && x_shaped(m, bd, s, b, *f),
        Term::Conv(b, f, g) => (match x_int_ty(m, ty) { Some(it) => ity_eq(&it, g), None => false }) && x_plain(b) && x_is_int(m, bd, s, b, f),
        Term::Tag(b, a) => x_int_ty(m, ty).is_some() && x_plain(b) && x_is_adt(m, bd, s, b, *a),
        Term::Meta(b) => x_int_ty(m, ty).is_some() && x_plain(b),
        t => x_plain(t),
    }
}

fn x_shapes(m: &MirCrate, bd: &Body, s: &StX, ts: &Terms, tys: &Vec<Ty>, k: usize) -> (r: bool)
    requires k <= tys@.len(),
    ensures r ==> shapes(*m, sn(*bd, sv(*s)), *ts, tys@.subrange(k as int, tys@.len() as int)),
        r && k == 0 ==> shapes(*m, sn(*bd, sv(*s)), *ts, tys@),
    decreases ts,
{
    let ghost q = tys@.subrange(k as int, tys@.len() as int);
    proof { if k == 0 { assert(q =~= tys@); } }
    match ts {
        Terms::Nil => k == tys.len(),
        Terms::Cons(t, r) => k < tys.len() && {
            proof { assert(q.drop_first() =~= tys@.subrange(k + 1, tys@.len() as int)); }
            x_shaped(m, bd, s, t, tys[k]) && x_shapes(m, bd, s, r, tys, k + 1)
        },
    }
}

fn x_shaped_all(m: &MirCrate, bd: &Body, s: &StX, ts: &Terms, ty: Ty) -> (r: bool)
    ensures r ==> shaped_all(*m, sn(*bd, sv(*s)), *ts, ty),
    decreases ts,
{
    match ts { Terms::Nil => true, Terms::Cons(t, r) => x_shaped(m, bd, s, t, ty) && x_shaped_all(m, bd, s, r, ty) }
}

/// The operands from `k` on, whose names are `ts`, have the types these are of.
fn x_args_shaped(m: &MirCrate, b: &Body, s: &StX, ts: &Terms, os: &Vec<Operand>, k: usize) -> (r: bool)
    requires k <= os@.len(),
    ensures r ==> (op_tys(*m, *b, os@, k as nat) matches Some(us) && shapes(*m, sn(*b, sv(*s)), *ts, us)),
    decreases ts,
{
    match ts {
        Terms::Nil => k == os.len(),
        Terms::Cons(t, r) => k < os.len() && match x_op_ty(m, b, &os[k]) {
            Some(u) => {
                let ok = x_shaped(m, b, s, t, u) && x_args_shaped(m, b, s, r, os, k + 1);
                proof { if ok { let us = op_tys(*m, *b, os@, (k + 1) as nat)->Some_0; assert((seq![u] + us).drop_first() =~= us); } }
                ok
            },
            None => false,
        },
    }
}

/// `Next`, for the reader.
pub enum NextX {
    Go(usize),
    Do(Act, Option<usize>, Option<usize>),
    Switch(Term),
    Return(Option<Term>),
    Never,
}

/// The branches of block `bb`, a `SwitchInt`.
pub open spec fn sw(b: Body, bb: usize) -> SwitchTargets { b.blocks@[bb as int].terminator.kind->SwitchInt_targets }

pub open spec fn nv(b: Body, bb: usize, n: NextX) -> Next {
    match n {
        NextX::Go(t) => Next::Go(t),
        NextX::Do(a, d, t) => Next::Do(a, d, t),
        NextX::Switch(t) => Next::Switch(t, sw(b, bb).branches@, sw(b, bb).otherwise),
        NextX::Return(r) => Next::Return(r),
        NextX::Never => Next::Never,
    }
}

fn x_target(bs: &Vec<(u128, usize)>, k: usize, v: u128, d: usize) -> (r: usize)
    requires k <= bs@.len(),
    ensures r == target(bs@, k as nat, v, d),
    decreases bs@.len() - k,
{
    if k >= bs.len() { d } else if bs[k].0 == v { bs[k].1 } else { x_target(bs, k + 1, v, d) }
}

fn x_block(m: &MirCrate, b: &Body, s: &mut StX, bb: usize) -> (r: Option<NextX>)
    ensures r matches Some(n) ==> block(*m, *b, sv(*old(s)), bb) == Some((sv(*final(s)), nv(*b, bb, n)))
        && (n is Switch ==> bb < b.blocks@.len() && b.blocks@[bb as int].terminator.kind is SwitchInt),
{
    if bb >= b.blocks.len() { return None; }
    let bl = &b.blocks[bb];
    if !x_stmts(m, b, s, &bl.statements, 0) { return None; }
    match &bl.terminator.kind {
        TerminatorKind::Goto { target } => Some(NextX::Go(*target)),
        TerminatorKind::SwitchInt { discr, targets } => match x_operand(m, s, discr) {
            Some(Term::Num(_, v)) => Some(NextX::Go(x_target(&targets.branches, 0, v as u128, targets.otherwise))),
            Some(t) => if x_asked(m, b, s, &t) { Some(NextX::Switch(t)) } else { None },
            None => None,
        },
        TerminatorKind::Return => {
            if s.l.len() == 0 || b.locals.len() == 0 { return None; }
            let r = cp_opt(&s.l[0]);
            if let Some(x) = &r { if !x_shaped(m, b, s, x, b.locals[0].ty) { return None; } }
            Some(NextX::Return(r))
        },
        TerminatorKind::Unreachable => Some(NextX::Never),
        TerminatorKind::Drop { place, target, .. } => if s.over { None } else { match x_read(s, place) {
            Some(x) => match x_place_ty(m, b, place) {
                Some(u) => if x_shaped(m, b, s, &x, u) { Some(NextX::Do(Act::Drop(Box::new(x)), None, Some(*target))) } else { None },
                None => None,
            },
            None => None,
        } },
        TerminatorKind::Call { func: Operand::Constant(c), args, destination, target, .. } => {
            if s.over || !matches!(c.const_.kind, ConstantKind::ZeroSized) || destination.projection.len() != 0 { return None; }
            let i = match x_item(m, c.const_.ty) { Some(i) => i, None => { return None; } };
            match x_operands(m, s, args, 0) {
                Some(ts) => if x_args_shaped(m, b, s, &ts, args, 0) { Some(NextX::Do(Act::Call(i, Box::new(ts)), Some(destination.local), *target)) } else { None },
                None => None,
            }
        },
        _ => None,
    }
}

// ------------------------------------------------------------------ the tree

/// The behaviour from block `bb` on; `Err`: the block where the model stops reading.
pub fn explore(m: &MirCrate, b: &Body, s: StX, bb: usize, fuel: usize) -> (r: Result<Tree, usize>)
    ensures r matches Ok(t) ==> tells(*m, *b, sv(s), bb, t),
    decreases fuel, 1nat, 0nat,
{
    hide(block);
    hide(tells);
    hide(tells_at);
    if fuel == 0 { return Err(bb); }
    let mut s = s;
    let ghost s0 = sv(s);
    let n = match x_block(m, b, &mut s, bb) { Some(n) => n, None => { return Err(bb); } };
    let ghost s1 = sv(s);
    match n {
        NextX::Go(t) => {
            let r = explore(m, b, s, t, fuel - 1)?;
            proof { lemma_go(*m, *b, s0, s1, bb, t, r); }
            Ok(r)
        },
        NextX::Return(x) => {
            let r = Tree::Return(x);
            proof { lemma_end(*m, *b, s0, s1, bb, Next::Return(x), r); }
            Ok(r)
        },
        NextX::Never => {
            proof { lemma_end(*m, *b, s0, s1, bb, Next::Never, Tree::Never); }
            Ok(Tree::Never)
        },
        NextX::Do(a, _d, None) => {
            let r = Tree::Stop(a);
            proof { lemma_end(*m, *b, s0, s1, bb, Next::Do(a, _d, None), r); }
            Ok(r)
        },
        NextX::Do(a, d, Some(t)) => {
            if s.n >= 1000 { return Err(bb); }
            let k = s.n;
            x_after(&mut s);
            s.n = k + 1;
            s.rets.push(d);
            if let Some(l) = d { if !x_write(&mut s, l, Term::Res(k)) { return Err(bb); } }
            let ghost s2 = sv(s);
            proof { assert(came_back(s1, d) == Some(s2)); }
            let t2 = explore(m, b, s, t, fuel - 1)?;
            proof { lemma_do(*m, *b, s0, s1, s2, bb, a, d, t, t2); }
            Ok(Tree::Do(a, Box::new(t2)))
        },
        NextX::Switch(x) => {
            let (bs, d) = match &b.blocks[bb].terminator.kind {
                TerminatorKind::SwitchInt { targets, .. } => (&targets.branches, targets.otherwise),
                _ => { return Err(bb); },
            };
            let cs = explore_at(m, b, &s, bs, 0, d, fuel - 1)?;
            proof { lemma_switch(*m, *b, s0, s1, bb, x, bs@, d, cs); }
            Ok(Tree::Match(Box::new(x), Box::new(cs)))
        },
    }
}

/// The behaviour after a branch on an unknown value: each case from branch `k` on, then the rest.
fn explore_at(m: &MirCrate, b: &Body, s: &StX, bs: &Vec<(u128, usize)>, k: usize, d: usize, fuel: usize) -> (r: Result<Cases, usize>)
    requires k <= bs@.len(),
    ensures r matches Ok(cs) ==> tells_at(*m, *b, sv(*s), bs@, k as nat, d, cs),
    decreases fuel, 2nat, bs@.len() - k,
{
    hide(tells);
    hide(tells_at);
    if k >= bs.len() {
        let t = explore(m, b, cp_st(s), d, fuel)?;
        proof { lemma_else(*m, *b, sv(*s), bs@, k as nat, d, t); }
        return Ok(Cases::Else(Box::new(t)));
    }
    let (x, t) = bs[k];
    if x > u64::MAX as u128 { return Err(t); }
    let t1 = explore(m, b, cp_st(s), t, fuel)?;
    let r = explore_at(m, b, s, bs, k + 1, d, fuel)?;
    proof { lemma_case(*m, *b, sv(*s), bs@, k as nat, d, x as u64, t1, r); }
    Ok(Cases::Case(x as u64, Box::new(t1), Box::new(r)))
}

// ------------------------------------------------------------------ after a panic

fn x_unwinds(u: &Json, q: &Vec<bool>) -> (r: bool)
    ensures r ==> unwinds(*u, q@),
{
    match u {
        Json::Str(w) => bytes_eq(w.as_slice(), b"Continue") || bytes_eq(w.as_slice(), b"Unreachable") || bytes_eq(w.as_slice(), b"Terminate"),
        Json::Obj(f) => f.len() == 1 && bytes_eq(f[0].0.as_slice(), b"Cleanup") && match &f[0].1 {
            Json::Num(false, k) => *k < q.len() as u128 && q[*k as usize],
            _ => false,
        },
        _ => false,
    }
}

fn at(q: &Vec<bool>, k: usize) -> (r: bool)
    ensures r == (k < q@.len() && q@[k as int]),
{
    k < q.len() && q[k]
}

fn all_at(q: &Vec<bool>, bs: &Vec<(u128, usize)>) -> (r: bool)
    ensures r ==> forall|k: int| 0 <= k < bs@.len() ==> (#[trigger] bs@[k]).1 < q@.len() && q@[bs@[k].1 as int],
{
    let mut i: usize = 0;
    while i < bs.len()
        invariant i <= bs@.len(), forall|k: int| 0 <= k < i ==> (#[trigger] bs@[k]).1 < q@.len() && q@[bs@[k].1 as int],
        decreases bs.len() - i,
    {
        if !at(q, bs[i].1) { return false; }
        i += 1;
    }
    true
}

fn x_quiet_term(t: &TerminatorKind, q: &Vec<bool>, cl: bool) -> (r: bool)
    ensures r ==> quiet_term(*t, q@, cl),
{
    match t {
        TerminatorKind::Goto { target } => !cl || at(q, *target),
        TerminatorKind::SwitchInt { targets, .. } => !cl || (at(q, targets.otherwise) && all_at(q, &targets.branches)),
        TerminatorKind::Drop { target, unwind, .. } => x_unwinds(unwind, q) && (!cl || at(q, *target)),
        TerminatorKind::Call { unwind, .. } => !cl && x_unwinds(unwind, q),
        TerminatorKind::Return => !cl,
        TerminatorKind::Resume | TerminatorKind::Abort | TerminatorKind::Unreachable => true,
        _ => false,
    }
}

/// The blocks from which every way on only drops: all, less those that call or return and those that lead to one, each
/// pass over the body taking away what the last one made wrong. `quiet_ok` checks the result; nothing is claimed here.
fn guess(b: &Body) -> (q: Vec<bool>)
    ensures q@.len() == b.blocks@.len(),
{
    let n = b.blocks.len();
    let mut q: Vec<bool> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant i <= n, n == b.blocks@.len(), q@.len() == i,
        decreases n - i,
    { q.push(true); i += 1; }
    let mut p: usize = 0;
    while p < n
        invariant n == b.blocks@.len(), q@.len() == n,
        decreases n - p,
    {
        let mut i: usize = 0;
        while i < n
            invariant i <= n, n == b.blocks@.len(), q@.len() == n,
            decreases n - i,
        {
            if q[i] {
                let ok = match &b.blocks[i].terminator.kind {
                    TerminatorKind::Goto { target } => at(&q, *target),
                    TerminatorKind::SwitchInt { targets, .. } => at(&q, targets.otherwise) && all_at(&q, &targets.branches),
                    TerminatorKind::Drop { target, .. } => at(&q, *target),
                    TerminatorKind::Resume | TerminatorKind::Abort | TerminatorKind::Unreachable => true,
                    _ => false,
                };
                if !ok { q.set(i, false); }
            }
            i += 1;
        }
        p += 1;
    }
    q
}

pub fn quiet_ok(b: &Body) -> (r: bool)
    ensures r ==> quiet(*b),
{
    let q = guess(b);
    let mut i: usize = 0;
    while i < b.blocks.len()
        invariant i <= b.blocks@.len(), q@.len() == b.blocks@.len(),
            forall|k: int| 0 <= k < i ==> quiet_term((#[trigger] b.blocks@[k]).terminator.kind, q@, q@[k]),
        decreases b.blocks.len() - i,
    {
        if !x_quiet_term(&b.blocks[i].terminator.kind, &q, q[i]) { return false; }
        i += 1;
    }
    proof { assert(closed(*b, q@)); }
    true
}

// ------------------------------------------------------------------ one fn

fn x_entry(b: &Body) -> (s: StX)
    ensures sv(s) == entry(*b),
{
    let mut l: Vec<Option<Term>> = Vec::new();
    let mut j: usize = 0;
    while j < b.locals.len()
        invariant j <= b.locals@.len(), l@.len() == j,
            forall|k: int| 0 <= k < j ==> #[trigger] l@[k] == if 1 <= k <= b.arg_count { Some(Term::Par(k as usize)) } else { None },
        decreases b.locals.len() - j,
    {
        l.push(if 1 <= j && j <= b.arg_count { Some(Term::Par(j)) } else { None });
        j += 1;
    }
    let s = StX { l, n: 0, lent: Vec::new(), raws: Vec::new(), over: false, rets: Vec::new() };
    proof { assert(sv(s).l =~= entry(*b).l); assert(sv(s).raws =~= entry(*b).raws); assert(sv(s).lent =~= entry(*b).lent); assert(sv(s).rets =~= entry(*b).rets); }
    s
}

proof fn lemma_told(m: MirCrate, b: Body, t: Tree)
    requires tells(m, b, entry(b), 0, t),
    ensures forall|w: Env, fuel: nat| (#[trigger] crun(m, b, w, start(b, w), 0, fuel)) matches Some(o) ==> told(m, b, w, t, 0, o),
{
    assert forall|w: Env, fuel: nat| (#[trigger] crun(m, b, w, start(b, w), 0, fuel)) matches Some(o) implies told(m, b, w, t, 0, crun(m, b, w, start(b, w), 0, fuel)->Some_0) by {
        assert(b.locals.len() == b.locals@.len());
        lemma_entry(m, b, w);
    }
}

// ------------------------------------------------------------------ no step is missing

fn steps_x(m: &MirCrate, t: Ty, ps: &Vec<ProjectionElem>, k: usize, shared: bool) -> (r: bool)
    requires k <= ps@.len(),
    ensures r ==> steps_ok(*m, t, ps@, k as nat, shared),
    decreases ps@.len() - k,
{
    if k >= ps.len() { return true; }
    let ok = match &ps[k] {
        ProjectionElem::Deref => match x_rigid(m, t) {
            Some(RigidTy::Ref(_, _, Mutability::Not)) => true,
            Some(RigidTy::Ref(_, _, _)) => !shared,
            _ => false,
        },
        ProjectionElem::Field(_, _) | ProjectionElem::Downcast(_) => true,
        ProjectionElem::ConstantIndex { from_end, .. } => !*from_end,
        _ => false,
    };
    ok && match x_proj_ty(m, t, &ps[k]) { Some(u) => steps_x(m, u, ps, k + 1, shared), None => false }
}

fn known_place_x(m: &MirCrate, b: &Body, p: &Place, shared: bool) -> (r: bool)
    ensures r ==> known_place(*m, *b, *p, shared),
{
    p.local < b.locals.len() && steps_x(m, b.locals[p.local].ty, &p.projection, 0, shared)
}

fn whole_x(b: &Body, p: &Place) -> (r: bool)
    ensures r == whole(*b, *p),
{
    p.projection.len() == 0 && p.local < b.locals.len()
}

fn derefs_x(ps: &Vec<ProjectionElem>) -> (r: bool)
    ensures r ==> derefs(ps@),
{
    let mut i: usize = 0;
    while i < ps.len()
        invariant i <= ps@.len(),
        decreases ps.len() - i,
    {
        if matches!(ps[i], ProjectionElem::Deref) { proof { assert(ps@[i as int] is Deref); } return true; }
        i += 1;
    }
    false
}

fn known_op_x(m: &MirCrate, tb: &Tabs, b: &Body, o: &Operand) -> (r: bool)
    requires tabs_ok(*m, *tb),
    ensures r ==> known_op(*m, *b, *o),
{
    match o { Operand::Copy(p) => known_place_x(m, b, p, false), Operand::Move(p) => known_place_x(m, b, p, false), Operand::Constant(c) => e_const_val(m, tb, c).is_ok(), _ => false }
}

fn known_ops_x(m: &MirCrate, tb: &Tabs, b: &Body, os: &Vec<Operand>) -> (r: bool)
    requires tabs_ok(*m, *tb),
    ensures r ==> known_ops(*m, *b, os@),
{
    let mut i: usize = 0;
    while i < os.len()
        invariant i <= os@.len(), tabs_ok(*m, *tb), forall|k: int| 0 <= k < i ==> known_op(*m, *b, #[trigger] os@[k]),
        decreases os.len() - i,
    {
        if !known_op_x(m, tb, b, &os[i]) { return false; }
        i += 1;
    }
    true
}

fn int_op_x(m: &MirCrate, b: &Body, o: &Operand) -> (r: bool)
    ensures r == int_op(*m, *b, *o),
{
    match x_op_ty(m, b, o) { Some(t) => x_int_ty(m, t).is_some(), None => false }
}

fn known_adt_x(a: &Adt) -> (r: bool)
    ensures r ==> known_adt(*a),
{
    if matches!(a.kind, AdtKind::Struct) { return true; }
    if !matches!(a.kind, AdtKind::Enum) { return false; }
    let mut i: usize = 0;
    while i < a.variants.len()
        invariant i <= a.variants@.len(), forall|k: int| 0 <= k < i ==> (#[trigger] a.variants@[k]).discr is Some,
        decreases a.variants.len() - i,
    {
        if a.variants[i].discr.is_none() { return false; }
        i += 1;
    }
    true
}

fn slice_ref_x(m: &MirCrate, b: &Body, o: &Operand) -> (r: bool)
    ensures r ==> slice_ref(*m, op_ty(*m, *b, *o)),
{
    let t = match x_op_ty(m, b, o) { Some(t) => t, None => return false };
    match x_rigid(m, t) {
        Some(RigidTy::Ref(_, p, Mutability::Not)) => match x_rigid(m, *p) { Some(RigidTy::Slice(_)) => true, _ => false },
        _ => false,
    }
}

fn known_cast_x(m: &MirCrate, b: &Body, k: &CastKind, o: &Operand, to: Ty) -> (r: bool)
    ensures r ==> match *k {
        CastKind::IntToInt => int_op(*m, *b, *o) && int_ty(*m, to) is Some,
        CastKind::PointerCoercion(PointerCoercion::Unsize) => to_slice(*m, op_ty(*m, *b, *o), to),
        _ => false,
    },
{
    match k {
        CastKind::IntToInt => int_op_x(m, b, o) && x_int_ty(m, to).is_some(),
        CastKind::PointerCoercion(PointerCoercion::Unsize) => x_to_slice(m, x_op_ty(m, b, o), to),
        _ => false,
    }
}

fn known_rv_x(m: &MirCrate, tb: &Tabs, b: &Body, rv: &Rvalue) -> (r: bool)
    requires tabs_ok(*m, *tb),
    ensures r ==> known_rv(*m, *b, *rv),
{
    match rv {
        Rvalue::Use(o, _) => known_op_x(m, tb, b, o),
        Rvalue::CopyForDeref(p) => known_place_x(m, b, p, false),
        Rvalue::Aggregate(k, os) => (match k { AggregateKind::Array(_) | AggregateKind::Tuple | AggregateKind::Adt(_, _, _, _, None) => true, _ => false }) && known_ops_x(m, tb, b, os),
        Rvalue::Ref(_, k, p) => match k {
            BorrowKind::Shared => known_place_x(m, b, p, true),
            BorrowKind::Mut { .. } => known_place_x(m, b, p, false) && (whole_x(b, p) || derefs_x(&p.projection)),
            _ => false,
        },
        Rvalue::AddressOf(k, p) => whole_x(b, p) && match k { Json::Str(w) => bytes_eq(w, b"Const") || bytes_eq(w, b"Mut"), _ => false },
        Rvalue::Discriminant(p) => known_place_x(m, b, p, false) && match x_place_ty(m, b, p) {
            Some(t) => match x_adt_row(m, t) { Some(a) => known_adt_x(a), None => false },
            None => false,
        },
        Rvalue::Cast(k, o, to) => known_op_x(m, tb, b, o) && known_cast_x(m, b, k, o, *to),
        Rvalue::UnaryOp(op, x) => (match op { UnOp::PtrMetadata => true, _ => false }) && known_op_x(m, tb, b, x) && slice_ref_x(m, b, x),
        _ => false,
    }
}

fn known_stmt_x(m: &MirCrate, tb: &Tabs, b: &Body, s: &Statement) -> (r: bool)
    requires tabs_ok(*m, *tb),
    ensures r ==> known_stmt(*m, *b, *s),
{
    match &s.kind {
        StatementKind::Assign(p, rv) => whole_x(b, p) && known_rv_x(m, tb, b, rv),
        StatementKind::StorageLive(_) | StatementKind::StorageDead(_) | StatementKind::Nop => true,
        _ => false,
    }
}

fn known_term_x(m: &MirCrate, tb: &Tabs, b: &Body, t: &TerminatorKind) -> (r: bool)
    requires tabs_ok(*m, *tb),
    ensures r ==> known_term(*m, *b, *t),
{
    match t {
        TerminatorKind::Goto { .. } | TerminatorKind::Return | TerminatorKind::Unreachable | TerminatorKind::Resume | TerminatorKind::Abort => true,
        TerminatorKind::Drop { place, .. } => known_place_x(m, b, place, false),
        TerminatorKind::SwitchInt { discr, .. } => known_op_x(m, tb, b, discr),
        TerminatorKind::Call { func, args, destination, .. } => (match x_callee_of(m, func) { Some((j, _)) => x_still(m, j), None => false }) && known_ops_x(m, tb, b, args)
            && whole_x(b, destination),
        _ => false,
    }
}

fn known_block_x(m: &MirCrate, tb: &Tabs, b: &Body, k: &BasicBlock) -> (r: bool)
    requires tabs_ok(*m, *tb),
    ensures r ==> known_block(*m, *b, *k),
{
    let mut i: usize = 0;
    while i < k.statements.len()
        invariant i <= k.statements@.len(), tabs_ok(*m, *tb), forall|j: int| 0 <= j < i ==> known_stmt(*m, *b, #[trigger] k.statements@[j]),
        decreases k.statements.len() - i,
    {
        if !known_stmt_x(m, tb, b, &k.statements[i]) { return false; }
        i += 1;
    }
    known_term_x(m, tb, b, &k.terminator.kind)
}

/// The first block that holds something `crun` has no rule for.
fn unknown(m: &MirCrate, tb: &Tabs, b: &Body) -> (r: Option<usize>)
    requires tabs_ok(*m, *tb),
    ensures r is None ==> forall|k: int| 0 <= k < b.blocks@.len() ==> known_block(*m, *b, #[trigger] b.blocks@[k]),
{
    let mut i: usize = 0;
    while i < b.blocks.len()
        invariant i <= b.blocks@.len(), tabs_ok(*m, *tb), forall|k: int| 0 <= k < i ==> known_block(*m, *b, #[trigger] b.blocks@[k]),
        decreases b.blocks.len() - i,
    {
        if !known_block_x(m, tb, b, &b.blocks[i]) { return Some(i); }
        i += 1;
    }
    None
}

/// The greatest of `d` at `ss`; a number no other is above if one of them is no block.
fn above(ss: &Vec<usize>, d: &Vec<usize>) -> (r: usize) {
    let mut r: usize = 0;
    let mut i: usize = 0;
    while i < ss.len()
        decreases ss.len() - i,
    {
        let x = if ss[i] < d.len() { d[ss[i]] } else { usize::MAX };
        if x > r { r = x; }
        i += 1;
    }
    r
}

/// How long the longest way on is, from each block: each pass sees one block further. `falls_x` checks the result; nothing is claimed here.
fn ranks(b: &Body) -> (d: Vec<usize>)
    ensures d@.len() == b.blocks@.len(),
{
    let n = b.blocks.len();
    let mut d: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant i <= n, n == b.blocks@.len(), d@.len() == i,
        decreases n - i,
    { d.push(0); i += 1; }
    let mut p: usize = 0;
    let mut more = true;
    while p < n && more
        invariant n == b.blocks@.len(), d@.len() == n,
        decreases n - p,
    {
        more = false;
        let mut i: usize = 0;
        while i < n
            invariant i <= n, n == b.blocks@.len(), d@.len() == n,
            decreases n - i,
        {
            let x = above(&succs(&b.blocks[i].terminator.kind), &d);
            if x < usize::MAX && d[i] <= x { d.set(i, x + 1); more = true; }
            i += 1;
        }
        p += 1;
    }
    d
}

fn falls_at_x(b: &Body, d: &Vec<usize>, k: usize) -> (r: bool)
    requires k < b.blocks@.len(), d@.len() == b.blocks@.len(),
    ensures r ==> falls_at(*b, nats(d@), k as int),
{
    let ss = succs(&b.blocks[k].terminator.kind);
    let mut i: usize = 0;
    while i < ss.len()
        invariant i <= ss@.len(), k < d@.len(), forall|j: int| 0 <= j < i ==> (#[trigger] ss@[j]) < d@.len() && d@[ss@[j] as int] < d@[k as int],
        decreases ss.len() - i,
    {
        if !(ss[i] < d.len() && d[ss[i]] < d[k]) { return false; }
        i += 1;
    }
    true
}

spec fn nats(d: Seq<usize>) -> Seq<nat> { d.map_values(|x: usize| x as nat) }

/// `b` has no loop.
fn falls_x(b: &Body) -> (r: bool)
    ensures r ==> exists|d: Seq<nat>| falls(*b, d),
{
    let d = ranks(b);
    let mut i: usize = 0;
    while i < b.blocks.len()
        invariant i <= b.blocks@.len(), d@.len() == b.blocks@.len(), forall|k: int| 0 <= k < i ==> #[trigger] falls_at(*b, nats(d@), k),
        decreases b.blocks.len() - i,
    {
        if !falls_at_x(b, &d, i) { return false; }
        i += 1;
    }
    proof { assert(falls(*b, nats(d@))); }
    true
}

/// What `insts[i]`, whose body is `b`, does; `Err`: the block where the model stops reading (`None`: what a panic reaches).
pub fn behaviour(m: &MirCrate, Ghost(i): Ghost<nat>, b: &Body) -> (r: Result<Tree, Option<usize>>)
    requires inst_body(*m, i) == Some(*b),
    ensures r matches Ok(t) ==> behaves(*m, i, t),
{
    if b.spread_arg.is_some() || !quiet_ok(b) || b.blocks.len() >= 1_000_000 { return Err(None); }
    let tb = match tabs(m) { Some(t) => t, None => return Err(None) };
    if let Some(bb) = unknown(m, &tb, b) { return Err(Some(bb)); }
    if !falls_x(b) { return Err(None); }
    match explore(m, b, x_entry(b), 0, b.blocks.len() + 1) { Ok(t) => { proof { lemma_told(*m, *b, t); } Ok(t) }, Err(bb) => Err(Some(bb)) }
}

} // verus!
