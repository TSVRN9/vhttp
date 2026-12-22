//! The forwarder check's reader: `explore` runs a body on symbols (`fwd::block`) and returns its behaviour as a tree,
//! proved to be what every run does (`fwd::behaves`).
use crate::fwd::*;
use crate::json::{bytes_eq, Json};
#[cfg(verus_keep_ghost)]
use crate::look::lemma_find;
use crate::look::{cp_ity, x_alloc_mem, x_call_row, x_inst_idx, x_int_ty, x_rigid};
use crate::lower::x_op_ty;
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{inst_body};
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
        Term::Two(a, b) => Term::Two(*a, *b),
        Term::Lit(a) => Term::Lit(*a),
        Term::Fn(a) => Term::Fn(*a),
        Term::Unit(a) => Term::Unit(*a),
        Term::Tuple(a) => Term::Tuple(Box::new(cps(a))),
        Term::Array(a) => Term::Array(Box::new(cps(a))),
        Term::Adt(a, b, c) => Term::Adt(*a, *b, Box::new(cps(c))),
        Term::Fld(a, b) => Term::Fld(Box::new(cp(a)), *b),
        Term::As(a, b) => Term::As(Box::new(cp(a)), *b),
        Term::Elem(a, b) => Term::Elem(Box::new(cp(a)), *b),
        Term::Star(a) => Term::Star(Box::new(cp(a))),
        Term::Ref(a) => Term::Ref(Box::new(cp(a))),
        Term::Mut(a) => Term::Mut(Box::new(cp(a))),
        Term::MutAt(q, a) => Term::MutAt(*q, Box::new(cp(a))),
        Term::RawAt(q, a) => Term::RawAt(*q, Box::new(cp(a))),
        Term::RawMutAt(q, a) => Term::RawMutAt(*q, Box::new(cp(a))),
        Term::Conv(a, f, b) => Term::Conv(Box::new(cp(a)), cp_ity(f), cp_ity(b)),
        Term::Cast(a) => Term::Cast(Box::new(cp(a))),
        Term::Tag(a) => Term::Tag(Box::new(cp(a))),
        Term::Meta(a) => Term::Meta(Box::new(cp(a))),
        Term::Eq(a, b) => Term::Eq(Box::new(cp(a)), Box::new(cp(b))),
        Term::And(a, b) => Term::And(Box::new(cp(a)), Box::new(cp(b))),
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

pub struct StX { pub l: Vec<Option<Term>>, pub n: usize, pub lent: Vec<usize>, pub raws: Vec<usize>, pub over: bool }

pub open spec fn sv(s: StX) -> St { St { l: s.l@, n: s.n as nat, lent: s.lent@, raws: s.raws@, over: s.over } }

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
    StX { l, n: s.n, lent: cp_ix(&s.lent), raws: cp_ix(&s.raws), over: s.over }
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

proof fn lemma_le_bound(bs: Seq<Option<u8>>)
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

fn x_lit(m: &MirCrate, a: &Allocation) -> (r: Option<Term>)
    ensures r is Some ==> r == lit(*m, *a),
{
    let bs = &a.bytes;
    if !(a.provenance.ptrs.len() == 1 && a.provenance.ptrs[0].0 == 0 && (bs.len() == 8 || bs.len() == 16) && x_all_set(bs)) { return None; }
    if x_le(bs, 0, 8) != 0 { return None; }
    let id = a.provenance.ptrs[0].1;
    match x_alloc_mem(m, id) {
        Some(x) => {
            if x.provenance.ptrs.len() == 0 && x_all_set(&x.bytes) && (bs.len() == 8 || x_le(bs, 8, 16) == x.bytes.len() as u64) {
                Some(Term::Lit(id))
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
            Some(k) => match m.calls[k].resolved { Some(i) => x_inst_idx(m, i), None => None },
            None => None,
        },
        _ => None,
    }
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

fn x_konst(m: &MirCrate, c: &MirConst) -> (r: Option<Term>)
    ensures r is Some ==> r == konst(*m, *c),
{
    match &c.kind {
        ConstantKind::ZeroSized => match x_rigid(m, c.ty) {
            Some(RigidTy::FnDef(_, _)) => match x_item(m, c.ty) { Some(i) => Some(Term::Fn(i)), None => None },
            Some(RigidTy::Adt(_, _)) => match x_adt_idx(m, c.ty) { Some(a) => Some(Term::Unit(a)), None => None },
            _ => None,
        },
        ConstantKind::Allocated(a) => {
            if a.provenance.ptrs.len() > 0 { return x_lit(m, a); }
            let n = a.bytes.len();
            if 1 <= n && n <= 8 && x_all_set(&a.bytes) {
                proof { assert(a.bytes@.subrange(0, n as int) =~= a.bytes@); }
                Some(Term::Num(n, x_le(&a.bytes, 0, n)))
            } else if n == 16 && x_all_set(&a.bytes) {
                Some(Term::Two(x_le(&a.bytes, 0, 8), x_le(&a.bytes, 8, 16)))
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
            if *from_end { return None; }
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
            if p.projection.len() == 0 { Some(Term::MutAt(x_lend(s, p.local), Box::new(x))) }
            else if x_far(&x) { Some(Term::Mut(Box::new(x))) } else { None }
        },
        _ => None,
    }
}

fn x_raw(s: &mut StX, k: &Json, p: &Place) -> (r: Option<Term>)
    ensures r matches Some(x) ==> raw(sv(*old(s)), *k, *p) == Some((sv(*final(s)), x)),
{
    let x = match x_read(s, p) { Some(x) => x, None => { return None; } };
    if p.projection.len() != 0 { return None; }
    match k {
        Json::Str(w) => {
            proof { assert(b"Mut"@.len() != b"Const"@.len()); }
            if bytes_eq(w.as_slice(), b"Const") {
                let q = x_lend(s, p.local);
                s.raws.push(p.local);
                Some(Term::RawAt(q, Box::new(x)))
            } else if bytes_eq(w.as_slice(), b"Mut") {
                let q = x_lend(s, p.local);
                s.raws.push(p.local);
                Some(Term::RawMutAt(q, Box::new(x)))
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

fn x_binary(op: &BinOp, x: Term, y: Term) -> (r: Option<Term>)
    ensures r is Some ==> r == binary(*op, x, y),
{
    match op {
        BinOp::Eq => Some(Term::Eq(Box::new(x), Box::new(y))),
        BinOp::BitAnd => Some(Term::And(Box::new(x), Box::new(y))),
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
                CastKind::PtrToPtr => true,
                CastKind::PointerCoercion(PointerCoercion::Unsize) => x_to_slice(m, x_op_ty(m, b, o), *to),
                _ => false,
            };
            if !ok { return None; }
            match x_operand(m, s, o) { Some(x) => Some(Term::Cast(Box::new(x))), None => None }
        },
        Rvalue::Aggregate(k, os) => {
            match x_operands(m, s, os, 0) { Some(ts) => x_gather(m, k, ts, t), None => None }
        },
        Rvalue::BinaryOp(op, a, b) => {
            let x = match x_operand(m, s, a) { Some(x) => x, None => { return None; } };
            let y = match x_operand(m, s, b) { Some(y) => y, None => { return None; } };
            x_binary(op, x, y)
        },
        Rvalue::UnaryOp(UnOp::PtrMetadata, a) => match x_operand(m, s, a) { Some(x) => Some(Term::Meta(Box::new(x))), None => None },
        Rvalue::Discriminant(p) => match x_read(s, p) { Some(x) => Some(Term::Tag(Box::new(x))), None => None },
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
            Some(t) => Some(NextX::Switch(t)),
            None => None,
        },
        TerminatorKind::Return => Some(NextX::Return(if s.l.len() > 0 { cp_opt(&s.l[0]) } else { None })),
        TerminatorKind::Unreachable => Some(NextX::Never),
        TerminatorKind::Drop { place, target, .. } => if s.over { None } else { match x_read(s, place) {
            Some(x) => Some(NextX::Do(Act::Drop(Box::new(x)), None, Some(*target))),
            None => None,
        } },
        TerminatorKind::Call { func: Operand::Constant(c), args, destination, target, .. } => {
            if s.over || !matches!(c.const_.kind, ConstantKind::ZeroSized) || destination.projection.len() != 0 { return None; }
            let i = match x_item(m, c.const_.ty) { Some(i) => i, None => { return None; } };
            match x_operands(m, s, args, 0) {
                Some(ts) => Some(NextX::Do(Act::Call(i, Box::new(ts)), Some(destination.local), *target)),
                None => None,
            }
        },
        _ => None,
    }
}

// ------------------------------------------------------------------ the tree

/// `t` is what every run from `s` at `bb` does.
pub open spec fn tells(m: MirCrate, b: Body, s: St, bb: usize, fuel: nat, t: Tree) -> bool {
    forall|w: World| #[trigger] run(m, b, w, s, bb, fuel) == Some(play(w, t, s.n))
}

/// Statements make no call.
proof fn lemma_stmts_n(m: MirCrate, b: Body, s: St, ss: Seq<Statement>, k: nat)
    ensures stmts(m, b, s, ss, k) matches Some(r) ==> r.n == s.n,
    decreases ss.len() - k,
{
    if k < ss.len() {
        if let Some(s2) = stmt(m, b, s, ss[k as int].kind) { lemma_stmts_n(m, b, s2, ss, k + 1); }
    }
}

proof fn lemma_block_n(m: MirCrate, b: Body, s: St, bb: usize)
    ensures block(m, b, s, bb) matches Some((r, _)) ==> r.n == s.n,
{
    if bb < b.blocks@.len() { lemma_stmts_n(m, b, s, b.blocks@[bb as int].statements@, 0); }
}

/// `block` hidden: a run's step is read off its result.
proof fn lemma_go(m: MirCrate, b: Body, s0: St, s1: St, bb: usize, t: usize, fuel: nat, r: Tree)
    requires fuel > 0, block(m, b, s0, bb) == Some((s1, Next::Go(t))), tells(m, b, s1, t, (fuel - 1) as nat, r),
    ensures tells(m, b, s0, bb, fuel, r),
{
    hide(block);
    lemma_block_n(m, b, s0, bb);
    assert forall|w: World| #[trigger] run(m, b, w, s0, bb, fuel) == Some(play(w, r, s0.n)) by {
        assert(run(m, b, w, s1, t, (fuel - 1) as nat) == Some(play(w, r, s1.n)));
    }
}

proof fn lemma_end(m: MirCrate, b: Body, s0: St, s1: St, bb: usize, n: Next, fuel: nat, r: Tree)
    requires fuel > 0, block(m, b, s0, bb) == Some((s1, n)),
        match n {
            Next::Return(x) => r == Tree::Return(x),
            Next::Never => r is Never,
            Next::Do(a, _, None) => r == Tree::Stop(a),
            _ => false,
        },
    ensures tells(m, b, s0, bb, fuel, r),
{
    hide(block);
    assert forall|w: World| #[trigger] run(m, b, w, s0, bb, fuel) == Some(play(w, r, s0.n)) by {}
}

proof fn lemma_do(m: MirCrate, b: Body, s0: St, s1: St, s2: St, bb: usize, a: Act, d: Option<usize>, t: usize, fuel: nat, r: Tree)
    requires fuel > 0, block(m, b, s0, bb) == Some((s1, Next::Do(a, d, Some(t)))), came_back(s1, d) == Some(s2),
        tells(m, b, s2, t, (fuel - 1) as nat, r),
    ensures tells(m, b, s0, bb, fuel, Tree::Do(a, Box::new(r))),
{
    hide(block);
    lemma_block_n(m, b, s0, bb);
    assert forall|w: World| #[trigger] run(m, b, w, s0, bb, fuel) == Some(play(w, Tree::Do(a, Box::new(r)), s0.n)) by {
        assert(run(m, b, w, s2, t, (fuel - 1) as nat) == Some(play(w, r, s2.n)));
    }
}

proof fn lemma_switch(m: MirCrate, b: Body, s0: St, s1: St, bb: usize, x: Term, bs: Seq<(u128, usize)>, d: usize, fuel: nat, cs: Cases)
    requires fuel > 0, block(m, b, s0, bb) == Some((s1, Next::Switch(x, bs, d))), tells_at(m, b, s1, bs, 0, d, (fuel - 1) as nat, cs),
    ensures tells(m, b, s0, bb, fuel, Tree::Match(Box::new(x), Box::new(cs))),
{
    hide(block);
    lemma_block_n(m, b, s0, bb);
    assert forall|w: World| #[trigger] run(m, b, w, s0, bb, fuel) == Some(play(w, Tree::Match(Box::new(x), Box::new(cs)), s0.n)) by {
        let v = (w.int)(x);
        assert(run(m, b, w, s1, target(bs, 0, v, d), (fuel - 1) as nat) == Some(play_at(w, v, cs, s1.n)));
    }
}

/// `cs` is what every run from `s` does that goes to the target of a value, the branches before `k` aside.
pub open spec fn tells_at(m: MirCrate, b: Body, s: St, bs: Seq<(u128, usize)>, k: nat, d: usize, fuel: nat, cs: Cases) -> bool {
    forall|w: World, v: u128| #![trigger run(m, b, w, s, target(bs, k, v, d), fuel)]
        run(m, b, w, s, target(bs, k, v, d), fuel) == Some(play_at(w, v, cs, s.n))
}

proof fn lemma_case(m: MirCrate, b: Body, s: St, bs: Seq<(u128, usize)>, k: nat, d: usize, fuel: nat, x: u64, t: Tree, r: Cases)
    requires k < bs.len(), bs[k as int].0 == x, tells(m, b, s, bs[k as int].1, fuel, t), tells_at(m, b, s, bs, k + 1, d, fuel, r),
    ensures tells_at(m, b, s, bs, k, d, fuel, Cases::Case(x, Box::new(t), Box::new(r))),
{
    hide(run);
    let cs = Cases::Case(x, Box::new(t), Box::new(r));
    assert forall|w: World, v: u128| #![trigger run(m, b, w, s, target(bs, k, v, d), fuel)]
        run(m, b, w, s, target(bs, k, v, d), fuel) == Some(play_at(w, v, cs, s.n)) by {
        if v == x { assert(run(m, b, w, s, bs[k as int].1, fuel) == Some(play(w, t, s.n))); }
        else { assert(run(m, b, w, s, target(bs, k + 1, v, d), fuel) == Some(play_at(w, v, r, s.n))); }
    }
}

/// The behaviour from block `bb` on; `Err`: the block where the model stops reading.
pub fn explore(m: &MirCrate, b: &Body, s: StX, bb: usize, fuel: usize) -> (r: Result<Tree, usize>)
    ensures r matches Ok(t) ==> tells(*m, *b, sv(s), bb, fuel as nat, t),
    decreases fuel, 1nat, 0nat,
{
    hide(block);
    hide(run);
    hide(tells);
    if fuel == 0 { return Err(bb); }
    let mut s = s;
    let ghost s0 = sv(s);
    let n = match x_block(m, b, &mut s, bb) { Some(n) => n, None => { return Err(bb); } };
    let ghost s1 = sv(s);
    let ghost f = fuel as nat;
    match n {
        NextX::Go(t) => {
            let r = explore(m, b, s, t, fuel - 1)?;
            proof { lemma_go(*m, *b, s0, s1, bb, t, f, r); }
            Ok(r)
        },
        NextX::Return(x) => {
            let r = Tree::Return(x);
            proof { lemma_end(*m, *b, s0, s1, bb, Next::Return(x), f, r); }
            Ok(r)
        },
        NextX::Never => {
            proof { lemma_end(*m, *b, s0, s1, bb, Next::Never, f, Tree::Never); }
            Ok(Tree::Never)
        },
        NextX::Do(a, _d, None) => {
            let r = Tree::Stop(a);
            proof { lemma_end(*m, *b, s0, s1, bb, Next::Do(a, _d, None), f, r); }
            Ok(r)
        },
        NextX::Do(a, d, Some(t)) => {
            if s.n >= 1000 { return Err(bb); }
            let k = s.n;
            x_after(&mut s);
            s.n = k + 1;
            if let Some(l) = d { if !x_write(&mut s, l, Term::Res(k)) { return Err(bb); } }
            let ghost s2 = sv(s);
            proof { assert(came_back(s1, d) == Some(s2)); }
            let t2 = explore(m, b, s, t, fuel - 1)?;
            proof { lemma_do(*m, *b, s0, s1, s2, bb, a, d, t, f, t2); }
            Ok(Tree::Do(a, Box::new(t2)))
        },
        NextX::Switch(x) => {
            let (bs, d) = match &b.blocks[bb].terminator.kind {
                TerminatorKind::SwitchInt { targets, .. } => (&targets.branches, targets.otherwise),
                _ => { return Err(bb); },
            };
            let cs = explore_at(m, b, &s, bs, 0, d, fuel - 1)?;
            proof { lemma_switch(*m, *b, s0, s1, bb, x, bs@, d, f, cs); }
            Ok(Tree::Match(Box::new(x), Box::new(cs)))
        },
    }
}

/// The behaviour after a branch on an unknown value: each case from branch `k` on, then the rest.
fn explore_at(m: &MirCrate, b: &Body, s: &StX, bs: &Vec<(u128, usize)>, k: usize, d: usize, fuel: usize) -> (r: Result<Cases, usize>)
    requires k <= bs@.len(),
    ensures r matches Ok(cs) ==> tells_at(*m, *b, sv(*s), bs@, k as nat, d, fuel as nat, cs),
    decreases fuel, 2nat, bs@.len() - k,
{
    hide(run);
    if k >= bs.len() { return Ok(Cases::Else(Box::new(explore(m, b, cp_st(s), d, fuel)?))); }
    let (x, t) = bs[k];
    if x > u64::MAX as u128 { return Err(t); }
    let t1 = explore(m, b, cp_st(s), t, fuel)?;
    let r = explore_at(m, b, s, bs, k + 1, d, fuel)?;
    proof { lemma_case(*m, *b, sv(*s), bs@, k as nat, d, fuel as nat, x as u64, t1, r); }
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
    let s = StX { l, n: 0, lent: Vec::new(), raws: Vec::new(), over: false };
    proof { assert(sv(s).l =~= entry(*b).l); assert(sv(s).raws =~= entry(*b).raws); assert(sv(s).lent =~= entry(*b).lent); }
    s
}

/// What `insts[i]`, whose body is `b`, does; `Err`: the block where the model stops reading (`None`: what a panic reaches).
pub fn behaviour(m: &MirCrate, Ghost(i): Ghost<nat>, b: &Body) -> (r: Result<Tree, Option<usize>>)
    requires inst_body(*m, i) == Some(*b),
    ensures r matches Ok(t) ==> behaves(*m, i, t),
{
    if b.spread_arg.is_some() || !quiet_ok(b) || b.blocks.len() >= 1_000_000 { return Err(None); }
    match explore(m, b, x_entry(b), 0, b.blocks.len() + 1) { Ok(t) => Ok(t), Err(bb) => Err(Some(bb)) }
}

} // verus!
