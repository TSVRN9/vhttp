//! The secret-reach check's length reads and alias bases (verified against `taint`'s `len_read` and `rv_bases`): per
//! analysed fn, which statements copy out a buffer's length (spec D7, a `length` entry's field), computed once.
use crate::json::bytes_eq;
#[cfg(verus_keep_ghost)]
use crate::json::digits;
use crate::look::*;
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::*;
#[allow(unused_imports)]
use crate::taint::*;
#[allow(unused_imports)]
use crate::taint_x::*;
use crate::text::dec;
use vstd::prelude::*;

verus! {

pub fn x_len_ty(m: &MirCrate, t: Ty, fuel: usize) -> (r: bool)
    ensures r == len_ty(*m, t, fuel as nat),
    decreases fuel,
{
    match x_rigid(m, t) {
        Some(RigidTy::Uint(UintTy::Usize)) => true,
        Some(RigidTy::Pat(base, _)) => fuel > 0 && x_len_ty(m, *base, fuel - 1),
        Some(RigidTy::Adt(_, _)) => {
            if fuel == 0 { return false; }
            match x_adt_row(m, t) {
                Some(a) => matches!(a.kind, AdtKind::Struct) && a.variants.len() == 1 && a.variants[0].fields.len() == 1
                    && x_len_ty(m, a.variants[0].fields[0], fuel - 1),
                None => false,
            }
        },
        _ => false,
    }
}

/// `len_entry(tp, name, f)`.
pub fn x_len_entry(tp: &TPol, name: &[u8], f: usize) -> (r: bool)
    ensures r == len_entry(*tp, name@, f as nat),
{
    let d = dec(f as u64);
    let mut k: usize = 0;
    while k < tp.lengths.len()
        invariant k <= tp.lengths@.len(), d@ == digits(f as nat),
            forall|q: int| 0 <= q < k ==> #[trigger] pv(tp.lengths@)[q] != (name@, digits(f as nat)),
        decreases tp.lengths.len() - k,
    {
        if bytes_eq(tp.lengths[k].0.as_slice(), name) && bytes_eq(tp.lengths[k].1.as_slice(), d.as_slice()) {
            proof { assert(pv(tp.lengths@)[k as int] == (name@, digits(f as nat))); }
            return true;
        }
        proof { assert(pv(tp.lengths@)[k as int] == (tp.lengths@[k as int].0@, tp.lengths@[k as int].1@)); }
        k += 1;
    }
    false
}

/// `ttys_along(m, t, ps, n)`.
pub fn x_ttys_along(m: &MirCrate, t: Ty, ps: &Vec<ProjectionElem>, n: usize) -> (r: Option<Ty>)
    requires n <= ps@.len(),
    ensures r == ttys_along(*m, t, ps@, n as nat),
{
    let mut u = t;
    let mut k: usize = 0;
    while k < n
        invariant k <= n, n <= ps@.len(), ttys_along(*m, t, ps@, k as nat) == Some(u),
        decreases n - k,
    {
        u = match x_tproj_ty(m, u, &ps[k]) {
            Some(v) => v,
            None => {
                proof { lemma_ttys_none(*m, t, ps@, (k + 1) as nat, n as nat); }
                return None;
            },
        };
        k += 1;
    }
    Some(u)
}

pub fn x_len_place(m: &MirCrate, tp: &TPol, b: &Body, p: &Place) -> (r: bool)
    ensures r == len_place(*m, *tp, *b, *p),
{
    let n = p.projection.len();
    if n == 0 || p.local >= b.locals.len() { return false; }
    match &p.projection[n - 1] {
        ProjectionElem::Field(f, fty) => {
            if !x_len_ty(m, *fty, 3) { return false; }
            match x_ttys_along(m, b.locals[p.local].ty, &p.projection, n - 1) {
                Some(u) => match x_adt_row(m, u) {
                    Some(a) => matches!(a.kind, AdtKind::Struct) && x_len_entry(tp, a.name.as_slice(), *f),
                    None => false,
                },
                None => false,
            }
        },
        _ => false,
    }
}

/// `len_struct(tp, name)`.
pub fn x_len_struct(tp: &TPol, name: &[u8]) -> (r: bool)
    ensures r == len_struct(*tp, name@),
{
    let mut k: usize = 0;
    while k < tp.lengths.len()
        invariant k <= tp.lengths@.len(), forall|q: int| 0 <= q < k ==> #[trigger] pv(tp.lengths@)[q].0 != name@,
        decreases tp.lengths.len() - k,
    {
        proof { assert(pv(tp.lengths@)[k as int] == (tp.lengths@[k as int].0@, tp.lengths@[k as int].1@)); }
        if bytes_eq(tp.lengths[k].0.as_slice(), name) {
            proof { assert(pv(tp.lengths@)[k as int].0 == name@); }
            return true;
        }
        k += 1;
    }
    false
}

/// `len_at(m, tp, b, p, k)`.
fn x_len_at(m: &MirCrate, tp: &TPol, b: &Body, p: &Place, k: usize) -> (r: bool)
    requires p.local < b.locals@.len(), k < p.projection@.len(),
    ensures r == len_at(*m, *tp, *b, *p, k as int),
{
    match &p.projection[k] {
        ProjectionElem::Field(f, _) => match x_ttys_along(m, b.locals[p.local].ty, &p.projection, k) {
            Some(u) => match x_adt_row(m, u) {
                Some(a) => matches!(a.kind, AdtKind::Struct) && x_len_entry(tp, a.name.as_slice(), *f),
                None => false,
            },
            None => true,
        },
        _ => false,
    }
}

/// `len_dest(m, tp, b, p)`.
pub fn x_len_dest(m: &MirCrate, tp: &TPol, b: &Body, p: &Place) -> (r: bool)
    ensures r == len_dest(*m, *tp, *b, *p),
{
    if p.local >= b.locals.len() { return false; }
    let mut k: usize = 0;
    while k < p.projection.len()
        invariant k <= p.projection@.len(), p.local < b.locals@.len(),
            forall|q: int| 0 <= q < k ==> !#[trigger] len_at(*m, *tp, *b, *p, q),
        decreases p.projection.len() - k,
    {
        if x_len_at(m, tp, b, p, k) { return true; }
        k += 1;
    }
    false
}

/// `len_borrow(m, tp, b, rv)`.
pub fn x_len_borrow(m: &MirCrate, tp: &TPol, b: &Body, rv: &Rvalue) -> (r: bool)
    ensures r == len_borrow(*m, *tp, *b, *rv),
{
    match rv {
        Rvalue::AddressOf(_, q) | Rvalue::Ref(_, _, q) | Rvalue::Reborrow(_, _, q) => x_len_dest(m, tp, b, q),
        _ => false,
    }
}

/// `len_free(m, tp, t, fuel)` (only implied).
pub fn x_len_free(m: &MirCrate, tp: &TPol, t: Ty, fuel: usize) -> (r: bool)
    ensures r ==> len_free(*m, *tp, t, fuel as nat),
    decreases fuel,
{
    if fuel == 0 { return false; }
    let f = fuel - 1;
    let r = match x_rigid(m, t) { Some(r) => r, None => return false };
    match r {
        RigidTy::Bool | RigidTy::Char | RigidTy::Int(_) | RigidTy::Uint(_) | RigidTy::Float(_) | RigidTy::Str
        | RigidTy::RawPtr(_, _) | RigidTy::Ref(_, _, _) | RigidTy::FnDef(_, _) | RigidTy::FnPtr(_) | RigidTy::Never => true,
        RigidTy::Pat(e, _) | RigidTy::Array(e, _) | RigidTy::Slice(e) => x_len_free(m, tp, *e, f),
        RigidTy::Tuple(ts) => {
            let mut k: usize = 0;
            while k < ts.len()
                invariant k <= ts@.len(), f + 1 == fuel, forall|q: int| 0 <= q < k ==> len_free(*m, *tp, #[trigger] ts@[q], f as nat),
                decreases ts.len() - k,
            {
                if !x_len_free(m, tp, ts[k], f) { return false; }
                k += 1;
            }
            true
        },
        RigidTy::Adt(_, _) => match x_adt_row(m, t) {
            Some(a) => {
                let st = matches!(a.kind, AdtKind::Struct);
                if !(st || matches!(a.kind, AdtKind::Enum)) || (st && x_len_struct(tp, a.name.as_slice())) { return false; }
                let mut v: usize = 0;
                while v < a.variants.len()
                    invariant v <= a.variants@.len(), f + 1 == fuel,
                        forall|vv: int, q: int| 0 <= vv < v && 0 <= q < a.variants@[vv].fields@.len()
                            ==> len_free(*m, *tp, #[trigger] a.variants@[vv].fields@[q], f as nat),
                    decreases a.variants.len() - v,
                {
                    let fs = &a.variants[v].fields;
                    let mut k: usize = 0;
                    while k < fs.len()
                        invariant k <= fs@.len(), v < a.variants@.len(), *fs == a.variants@[v as int].fields, f + 1 == fuel,
                            forall|vv: int, q: int| 0 <= vv < v && 0 <= q < a.variants@[vv].fields@.len()
                                ==> len_free(*m, *tp, #[trigger] a.variants@[vv].fields@[q], f as nat),
                            forall|q: int| 0 <= q < k ==> len_free(*m, *tp, #[trigger] fs@[q], f as nat),
                        decreases fs.len() - k,
                    {
                        if !x_len_free(m, tp, fs[k], f) { return false; }
                        k += 1;
                    }
                    v += 1;
                }
                true
            },
            None => false,
        },
        _ => false,
    }
}

/// `stmt_lr`: the statement copies or moves out a buffer's length, or borrows one.
pub fn x_stmt_lr(m: &MirCrate, tp: &TPol, b: &Body, s: &Statement) -> (r: bool)
    ensures r == stmt_lr(*m, *tp, *b, *s),
{
    match &s.kind {
        StatementKind::Assign(_, Rvalue::Use(Operand::Copy(p), _)) | StatementKind::Assign(_, Rvalue::Use(Operand::Move(p), _)) =>
            x_len_place(m, tp, b, p),
        StatementKind::Assign(_, rv) => x_len_borrow(m, tp, b, rv),
        _ => false,
    }
}

/// The `stmt_lr` table of body `b`, per block and statement.
pub fn lr_table(m: &MirCrate, tp: &TPol, b: &Body) -> (r: Vec<Vec<bool>>)
    ensures lr_ok(*m, *tp, *b, r@),
{
    let mut r: Vec<Vec<bool>> = Vec::new();
    let mut bb: usize = 0;
    while bb < b.blocks.len()
        invariant bb <= b.blocks@.len(), r@.len() == bb,
            forall|x: int| 0 <= x < bb ==> (#[trigger] r@[x])@.len() == b.blocks@[x].statements@.len()
                && forall|k: int| 0 <= k < r@[x]@.len() ==> r@[x]@[k] == stmt_lr(*m, *tp, *b, #[trigger] b.blocks@[x].statements@[k]),
        decreases b.blocks.len() - bb,
    {
        let ss = &b.blocks[bb].statements;
        let mut v: Vec<bool> = Vec::new();
        let mut k: usize = 0;
        while k < ss.len()
            invariant k <= ss@.len(), v@.len() == k, bb < b.blocks@.len(), *ss == b.blocks@[bb as int].statements,
                forall|q: int| 0 <= q < k ==> v@[q] == stmt_lr(*m, *tp, *b, #[trigger] ss@[q]),
            decreases ss.len() - k,
        {
            v.push(x_stmt_lr(m, tp, b, &ss[k]));
            k += 1;
        }
        r.push(v);
        bb += 1;
    }
    r
}

pub fn x_op_base(x: &Operand, out: &mut Vec<usize>)
    ensures nv(final(out)@) == nv(old(out)@) + op_base(*x),
{
    let ghost o = out@;
    match x {
        Operand::Copy(p) | Operand::Move(p) => out.push(p.local),
        _ => {},
    }
    proof { assert(nv(out@) =~= nv(o) + op_base(*x)); }
}

pub fn x_ops_base(os: &Vec<Operand>, out: &mut Vec<usize>)
    ensures nv(final(out)@) == nv(old(out)@) + ops_base(os@),
{
    let ghost o = out@;
    let mut k: usize = 0;
    while k < os.len()
        invariant k <= os@.len(), nv(out@) == nv(o) + ops_base(os@.subrange(0, k as int)),
        decreases os.len() - k,
    {
        proof {
            assert(os@.subrange(0, k + 1).drop_last() =~= os@.subrange(0, k as int));
            assert(os@.subrange(0, k + 1).last() == os@[k as int]);
        }
        x_op_base(&os[k], out);
        k += 1;
        proof { assert(nv(out@) =~= nv(o) + ops_base(os@.subrange(0, k as int))); }
    }
    proof { assert(os@.subrange(0, os@.len() as int) =~= os@); }
}

pub fn x_rv_bases(rv: &Rvalue) -> (r: Vec<usize>)
    ensures nv(r@) == rv_bases(*rv),
{
    let mut out: Vec<usize> = Vec::new();
    match rv {
        Rvalue::AddressOf(_, p) | Rvalue::CopyForDeref(p) | Rvalue::Discriminant(p) | Rvalue::Len(p)
        | Rvalue::Ref(_, _, p) | Rvalue::Reborrow(_, _, p) => out.push(p.local),
        Rvalue::Aggregate(_, os) => x_ops_base(os, &mut out),
        Rvalue::BinaryOp(_, a, b) | Rvalue::CheckedBinaryOp(_, a, b) => {
            x_op_base(a, &mut out);
            x_op_base(b, &mut out);
        },
        Rvalue::Cast(_, x, _) | Rvalue::Repeat(x, _) | Rvalue::UnaryOp(_, x) | Rvalue::Use(x, _) => x_op_base(x, &mut out),
        _ => {},
    }
    proof { assert(nv(out@) =~= rv_bases(*rv)); }
    out
}

pub fn x_op_proj(o: &Operand) -> (r: bool)
    ensures r == op_proj(*o),
{
    match o { Operand::Copy(p) | Operand::Move(p) => p.projection.len() > 0, _ => false }
}

fn x_ops_proj(os: &Vec<Operand>) -> (r: bool)
    ensures r == exists|k: int| 0 <= k < os@.len() && op_proj(#[trigger] os@[k]),
{
    let mut k: usize = 0;
    while k < os.len()
        invariant k <= os@.len(), forall|q: int| 0 <= q < k ==> !op_proj(#[trigger] os@[q]),
        decreases os.len() - k,
    {
        if x_op_proj(&os[k]) { return true; }
        k += 1;
    }
    false
}

pub fn x_rv_proj(rv: &Rvalue) -> (r: bool)
    ensures r == rv_proj(*rv),
{
    match rv {
        Rvalue::AddressOf(_, p) | Rvalue::CopyForDeref(p) | Rvalue::Discriminant(p) | Rvalue::Len(p)
        | Rvalue::Ref(_, _, p) | Rvalue::Reborrow(_, _, p) => p.projection.len() > 0,
        Rvalue::Aggregate(_, os) => x_ops_proj(os),
        Rvalue::BinaryOp(_, a, b) | Rvalue::CheckedBinaryOp(_, a, b) => x_op_proj(a) || x_op_proj(b),
        Rvalue::Cast(_, x, _) | Rvalue::Repeat(x, _) | Rvalue::UnaryOp(_, x) | Rvalue::Use(x, _) => x_op_proj(x),
        _ => false,
    }
}

// ------------------------------------------------------------------ hygiene beyond the claim

/// The index of the `length` entry naming field `f` of struct `name`, if any.
fn entry_at(tp: &TPol, name: &[u8], f: usize) -> Option<usize> {
    let d = dec(f as u64);
    let mut k: usize = 0;
    while k < tp.lengths.len()
        decreases tp.lengths.len() - k,
    {
        if bytes_eq(tp.lengths[k].0.as_slice(), name) && bytes_eq(tp.lengths[k].1.as_slice(), d.as_slice()) { return Some(k); }
        k += 1;
    }
    None
}

/// Marks in `found` each `length` entry naming a field of a length's type of a struct dump `m` holds.
pub fn lengths_found(m: &MirCrate, tp: &TPol, found: &mut Vec<bool>)
    ensures final(found)@.len() == old(found)@.len(),
{
    let mut a: usize = 0;
    while a < m.adts.len()
        invariant found@.len() == old(found)@.len(),
        decreases m.adts.len() - a,
    {
        let r = &m.adts[a];
        if matches!(r.kind, AdtKind::Struct) && r.variants.len() == 1 {
            let fs = &r.variants[0].fields;
            let mut f: usize = 0;
            while f < fs.len()
                invariant found@.len() == old(found)@.len(),
                decreases fs.len() - f,
            {
                if let Some(k) = entry_at(tp, r.name.as_slice(), f) {
                    if k < found.len() && x_len_ty(m, fs[f], 3) { found.set(k, true); }
                }
                f += 1;
            }
        }
        a += 1;
    }
}

/// Marks in `used` each `length` entry some length read of a reached fn of dump `m` relies on: one whose place's local
/// is tainted (`t` cut at `off`), so that without the entry its result would be.
pub fn lengths_used(m: &MirCrate, tp: &TPol, tabs: &Vec<FnTab>, off: &Vec<usize>, t: &Vec<bool>, used: &mut Vec<bool>)
    ensures final(used)@.len() == old(used)@.len(),
{
    let mut i: usize = 0;
    while i < tabs.len() && i < m.insts.len() && i + 1 < off.len()
        invariant used@.len() == old(used)@.len(),
        decreases tabs.len() - i,
    {
        let (lo, hi) = (off[i], off[i + 1]);
        let tab = &tabs[i];
        if tab.analysed && lo <= hi && hi <= t.len() {
            if let Some(b) = x_inst_body(m, i) {
                let lrs = &tab.lr;
                let mut bb: usize = 0;
                while bb < b.blocks.len() && bb < lrs.len()
                    invariant lo <= hi, hi <= t@.len(), used@.len() == old(used)@.len(),
                    decreases b.blocks.len() - bb,
                {
                    let ss = &b.blocks[bb].statements;
                    let lr = &lrs[bb];
                    let mut k: usize = 0;
                    while k < ss.len() && k < lr.len()
                        invariant lo <= hi, hi <= t@.len(), used@.len() == old(used)@.len(),
                        decreases ss.len() - k,
                    {
                        if lr[k] {
                            if let StatementKind::Assign(_, Rvalue::Use(Operand::Copy(p) | Operand::Move(p), _)) = &ss[k].kind {
                                let n = p.projection.len();
                                if n > 0 && p.local < b.locals.len() && p.local < hi - lo && t[lo + p.local] {
                                    if let ProjectionElem::Field(f, _) = &p.projection[n - 1] {
                                        if let Some(u) = x_ttys_along(m, b.locals[p.local].ty, &p.projection, n - 1) {
                                            if let Some(a) = x_adt_row(m, u) {
                                                if let Some(e) = entry_at(tp, a.name.as_slice(), *f) {
                                                    if e < used.len() { used.set(e, true); }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        k += 1;
                    }
                    bb += 1;
                }
            }
        }
        i += 1;
    }
}

} // verus!
