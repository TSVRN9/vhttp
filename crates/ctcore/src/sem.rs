//! Spec semantics of the core language (trusted): values, places, statements, intrinsics, calls
//! and fuelled runs that return the final frame, the leakage event trace and the step count.
//! Totality: shape mismatches read `Unit` and make writes no-ops; out-of-bounds indices read
//! `Unit` and make writes no-ops. Only `Abort`, a failed `Assert`, fuel exhaustion, Vec length
//! overflow, and (excluded by `wf`) an out-of-range fn or block index give `None`.
#[allow(unused_imports)]
use crate::syntax::*;
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ values

/// `Int(n)` holds a raw bit pattern: the low `bits(ty)` bits of the value, zero-extended to
/// u128. The width comes from the instruction, not the value.
pub enum Val { Int(u128), Unit, Tup(Seq<Val>), Adt(nat, Seq<Val>), Arr(Seq<Val>), Shr(Box<Val>), Mut(Loc) }

/// A local or slot of the current frame plus a resolved path.
pub struct Loc { pub root: Root, pub path: Seq<PE> }

pub enum Root { Local(nat), Slot(nat) }

pub enum PE { Field(nat), Index(nat), Variant(nat) }

/// Slot `j` holds the copied-in pointee of parameter `1 + j` when that parameter is `&mut`.
pub struct Frame { pub locals: Seq<Val>, pub slots: Seq<Val> }

/// `Tick(k)` and `Mint` are emitted by calls of the marked fns (`call_ev`), first in the callee's part of the trace.
pub enum Event { Cond(u128), Idx(u128), DivOps(u128, u128), Shamt(u128), Declass(Val), Alloc(u128), Range(u128, u128), Tick(u128), Mint }

pub type Res = Option<(Frame, Seq<Event>, nat)>;

pub spec const USIZE_MAX: nat = 0xffff_ffff_ffff_ffff;

// ------------------------------------------------------------------ arithmetic

pub open spec fn bits(ty: IntTy) -> nat {
    match ty {
        IntTy::U8 | IntTy::I8 => 8,
        IntTy::U16 | IntTy::I16 => 16,
        IntTy::U32 | IntTy::I32 => 32,
        IntTy::U64 | IntTy::I64 | IntTy::Usize | IntTy::Isize => 64,
        IntTy::U128 | IntTy::I128 => 128,
        IntTy::Bool => 1,
    }
}

pub open spec fn signed(ty: IntTy) -> bool {
    ty is I8 || ty is I16 || ty is I32 || ty is I64 || ty is I128 || ty is Isize
}

/// The low `bits(ty)` bits of `x` (two's complement for negative `x`).
pub open spec fn trunc(ty: IntTy, x: int) -> u128 {
    (x % (vstd::arithmetic::power2::pow2(bits(ty)) as int)) as u128
}

/// Unsigned reading of the low `bits(ty)` bits of `a`.
pub open spec fn uval(ty: IntTy, a: u128) -> int {
    (a as int) % (vstd::arithmetic::power2::pow2(bits(ty)) as int)
}

/// Reading of `a` at type `ty`: two's complement for signed types.
pub open spec fn ival(ty: IntTy, a: u128) -> int {
    let u = uval(ty, a);
    if signed(ty) && u >= vstd::arithmetic::power2::pow2((bits(ty) - 1) as nat) { u - vstd::arithmetic::power2::pow2(bits(ty)) } else { u }
}

pub open spec fn abs(x: int) -> int { if x < 0 { -x } else { x } }

/// Division truncating toward zero, as Rust's `/` on signed ints.
pub open spec fn tdiv(x: int, y: int) -> int {
    let q = abs(x) / abs(y);
    if (x < 0) != (y < 0) { -q } else { q }
}

/// Remainder with the sign of the dividend, as Rust's `%` on signed ints.
pub open spec fn trem(x: int, y: int) -> int {
    let r = abs(x) % abs(y);
    if x < 0 { -r } else { r }
}

pub open spec fn b2i(b: bool) -> u128 { if b { 1 } else { 0 } }

/// Rust's release-mode (wrapping) binary operators at type `ty`: shifts mask the amount to the
/// bit width, `/` and `%` by 0 give 0, comparisons give 0/1.
#[verifier::opaque]
pub open spec fn binop(op: BinOp, ty: IntTy, a: u128, b: u128) -> u128 {
    let (x, y) = (ival(ty, a), ival(ty, b));
    let sh = (uval(ty, b) % (bits(ty) as int)) as nat;
    match op {
        BinOp::Add => trunc(ty, x + y),
        BinOp::Sub => trunc(ty, x - y),
        BinOp::Mul => trunc(ty, x * y),
        BinOp::Div => if y == 0 { 0 } else { trunc(ty, tdiv(x, y)) },
        BinOp::Rem => if y == 0 { 0 } else { trunc(ty, trem(x, y)) },
        BinOp::BitXor => trunc(ty, (a ^ b) as int),
        BinOp::BitAnd => trunc(ty, (a & b) as int),
        BinOp::BitOr => trunc(ty, (a | b) as int),
        BinOp::Shl => trunc(ty, x * vstd::arithmetic::power2::pow2(sh)),
        BinOp::Shr => trunc(ty, x / (vstd::arithmetic::power2::pow2(sh) as int)),
        BinOp::Eq => b2i(x == y),
        BinOp::Ne => b2i(x != y),
        BinOp::Lt => b2i(x < y),
        BinOp::Le => b2i(x <= y),
        BinOp::Gt => b2i(x > y),
        BinOp::Ge => b2i(x >= y),
    }
}

/// `!` (bitwise; on Bool, logical) and wrapping negation at type `ty`.
#[verifier::opaque]
pub open spec fn unop(op: UnOp, ty: IntTy, a: u128) -> u128 {
    match op {
        UnOp::Not => trunc(ty, vstd::arithmetic::power2::pow2(bits(ty)) - 1 - uval(ty, a)),
        UnOp::Neg => trunc(ty, -ival(ty, a)),
    }
}

/// `as` between int types: sign-extends from a signed source, then truncates to `to`.
#[verifier::opaque]
pub open spec fn cast(from: IntTy, to: IntTy, a: u128) -> u128 {
    trunc(to, ival(from, a))
}

pub open spec fn as_int(v: Val) -> u128 {
    match v { Val::Int(n) => n, _ => 0 }
}

pub open spec fn op_ev(op: BinOp, a: u128, b: u128) -> Seq<Event> {
    match op {
        BinOp::Div | BinOp::Rem => seq![Event::DivOps(a, b)],
        BinOp::Shl | BinOp::Shr => seq![Event::Shamt(b)],
        _ => seq![],
    }
}

// ------------------------------------------------------------------ value navigation

pub open spec fn nth(vs: Seq<Val>, i: nat) -> Val {
    if i < vs.len() { vs[i as int] } else { Val::Unit }
}

/// `vs` extended with `Unit` to at least `n` elements.
pub open spec fn pad(vs: Seq<Val>, n: nat) -> Seq<Val> {
    if vs.len() < n { vs + Seq::new((n - vs.len()) as nat, |j: int| Val::Unit) } else { vs }
}

pub open spec fn get(v: Val, e: PE) -> Val {
    match (v, e) {
        (Val::Tup(vs), PE::Field(i)) => nth(vs, i),
        (Val::Adt(_, vs), PE::Field(i)) => nth(vs, i),
        (Val::Arr(vs), PE::Index(i)) => nth(vs, i),
        (Val::Adt(_, vs), PE::Variant(k)) => Val::Adt(k, vs),
        _ => Val::Unit,
    }
}

/// Writing through `Variant(k)` keeps the stored variant: only `SetDiscr` and aggregates change it.
pub open spec fn put(v: Val, e: PE, w: Val) -> Val {
    match (v, e) {
        (Val::Tup(vs), PE::Field(i)) => Val::Tup(pad(vs, i + 1).update(i as int, w)),
        (Val::Adt(k, vs), PE::Field(i)) => Val::Adt(k, pad(vs, i + 1).update(i as int, w)),
        (Val::Arr(vs), PE::Index(i)) => if i < vs.len() { Val::Arr(vs.update(i as int, w)) } else { v },
        (Val::Adt(k, _), PE::Variant(_)) => match w { Val::Adt(_, ws) => Val::Adt(k, ws), _ => v },
        _ => v,
    }
}

pub open spec fn read_at(v: Val, path: Seq<PE>) -> Val
    decreases path.len(),
{
    if path.len() == 0 { v } else { read_at(get(v, path[0]), path.drop_first()) }
}

pub open spec fn write_at(v: Val, path: Seq<PE>, w: Val) -> Val
    decreases path.len(),
{
    if path.len() == 0 { w } else { put(v, path[0], write_at(get(v, path[0]), path.drop_first(), w)) }
}

/// Every `Arr` inside `v` has length <= `USIZE_MAX` (2^64 − 1).
pub open spec fn len_ok(v: Val) -> bool
    decreases v,
{
    match v {
        Val::Tup(vs) => forall|i: int| 0 <= i < vs.len() ==> len_ok(#[trigger] vs[i]),
        Val::Adt(_, vs) => forall|i: int| 0 <= i < vs.len() ==> len_ok(#[trigger] vs[i]),
        Val::Arr(vs) => vs.len() <= USIZE_MAX && forall|i: int| 0 <= i < vs.len() ==> len_ok(#[trigger] vs[i]),
        Val::Shr(b) => len_ok(*b),
        _ => true,
    }
}

// ------------------------------------------------------------------ frames and places

// The seam for `Root` and `Frame`. Frames are built by `mk_frame`/`with_locals`/`with_slots`/`callee_frame`, roots are
// classified by `root_local`/`root_slot` and addressed by `root_live`/`root_cell`/`root_put` (all `#[verifier::inline]`,
// so a proof sees the same terms as before). Matches on `Root` stay in this block, in `read_loc`/`write_loc`, in `ct.rs`
// (`root_lab`, `root_ok`), and in the dispatch lemmas `lemma_agree_cell`, `lemma_agree_put` and `lemma_plc_cell`
// (`ct_lemmas.rs`).
// A new root kind or frame field changes those, not their users.

#[verifier::inline]
pub open spec fn mk_frame(locals: Seq<Val>, slots: Seq<Val>) -> Frame { Frame { locals, slots } }

#[verifier::inline]
pub open spec fn with_locals(fr: Frame, locals: Seq<Val>) -> Frame { Frame { locals, ..fr } }

#[verifier::inline]
pub open spec fn with_slots(fr: Frame, slots: Seq<Val>) -> Frame { Frame { slots, ..fr } }

/// A callee's frame: new `locals` and `slots`, every other field of the caller's `fr` carried over (the heap, CT-H §7.2).
/// `mk_frame` is only for frames with no caller: `init_entry`, ctmir's `mir_entry` and `fv` (see their comments).
#[verifier::inline]
pub open spec fn callee_frame(fr: Frame, locals: Seq<Val>, slots: Seq<Val>) -> Frame { with_slots(with_locals(fr, locals), slots) }

/// `Some(x)` for the local `x`.
#[verifier::inline]
pub open spec fn root_local(r: Root) -> Option<nat> {
    match r { Root::Local(x) => Some(x), Root::Slot(_) => None }
}

/// `Some(j)` for the slot `j`.
#[verifier::inline]
pub open spec fn root_slot(r: Root) -> Option<nat> {
    match r { Root::Local(_) => None, Root::Slot(j) => Some(j) }
}

/// The root names a cell of `fr`.
#[verifier::inline]
pub open spec fn root_live(fr: Frame, r: Root) -> bool {
    match r { Root::Local(i) => i < fr.locals.len(), Root::Slot(j) => j < fr.slots.len() }
}

/// The value in the root's cell (`Unit` when it is not live).
#[verifier::inline]
pub open spec fn root_cell(fr: Frame, r: Root) -> Val {
    match r { Root::Local(i) => nth(fr.locals, i), Root::Slot(j) => nth(fr.slots, j) }
}

/// `fr` with the root's cell replaced by `v` (`fr` itself when it is not live).
#[verifier::inline]
pub open spec fn root_put(fr: Frame, r: Root, v: Val) -> Frame {
    match r {
        Root::Local(i) => if i < fr.locals.len() { with_locals(fr, fr.locals.update(i as int, v)) } else { fr },
        Root::Slot(j) => if j < fr.slots.len() { with_slots(fr, fr.slots.update(j as int, v)) } else { fr },
    }
}

/// `root_put` moves only the cell the root names.
pub proof fn lemma_root_put(fr: Frame, r: Root, v: Val, g: Frame)
    requires g == root_put(fr, r, v),
    ensures
        g.locals.len() == fr.locals.len(),
        g.slots.len() == fr.slots.len(),
        forall|x: int| 0 <= x < fr.locals.len() ==> #[trigger] g.locals[x]
            == (if root_live(fr, r) && root_local(r) == Some(x as nat) { v } else { fr.locals[x] }),
        forall|j: int| 0 <= j < fr.slots.len() ==> #[trigger] g.slots[j]
            == (if root_live(fr, r) && root_slot(r) == Some(j as nat) { v } else { fr.slots[j] }),
{
}

/// A second `root_put` at the same root overwrites the first.
pub proof fn lemma_root_put_put(fr: Frame, r: Root, a: Val, b: Val)
    ensures
        root_live(root_put(fr, r, a), r) == root_live(fr, r),
        root_put(root_put(fr, r, a), r, b) == root_put(fr, r, b),
{
    match r {
        Root::Local(i) => if i < fr.locals.len() { assert(fr.locals.update(i as int, a).update(i as int, b) =~= fr.locals.update(i as int, b)); },
        Root::Slot(j) => if j < fr.slots.len() { assert(fr.slots.update(j as int, a).update(j as int, b) =~= fr.slots.update(j as int, b)); },
    }
}

/// A live root's cell is an entry of `locals` or of `slots`.
pub proof fn lemma_root_cell(fr: Frame, r: Root)
    requires root_live(fr, r),
    ensures
        root_local(r) matches Some(x) ==> x < fr.locals.len() && root_cell(fr, r) == fr.locals[x as int],
        root_slot(r) matches Some(j) ==> j < fr.slots.len() && root_cell(fr, r) == fr.slots[j as int],
{
}

pub open spec fn read_loc(fr: Frame, l: Loc) -> Val {
    match l.root {
        Root::Local(i) => read_at(nth(fr.locals, i), l.path),
        Root::Slot(j) => read_at(nth(fr.slots, j), l.path),
    }
}

pub open spec fn write_loc(fr: Frame, l: Loc, w: Val) -> Frame {
    match l.root {
        Root::Local(i) => if i < fr.locals.len() {
            with_locals(fr, fr.locals.update(i as int, write_at(fr.locals[i as int], l.path, w)))
        } else { fr },
        Root::Slot(j) => if j < fr.slots.len() {
            with_slots(fr, fr.slots.update(j as int, write_at(fr.slots[j as int], l.path, w)))
        } else { fr },
    }
}

/// `read_loc` and `write_loc` go through the root's cell (H-B review §2): the interface by which `ct_lemmas`' read and
/// write lemmas, which hide both, rewrite through `root_cell`/`root_put`.
pub proof fn lemma_loc_cell(fr: Frame, l: Loc, w: Val)
    ensures
        read_loc(fr, l) == read_at(root_cell(fr, l.root), l.path),
        write_loc(fr, l, w) == root_put(fr, l.root, write_at(root_cell(fr, l.root), l.path, w)),
{
}

pub open spec fn local_loc(x: nat) -> Loc { Loc { root: Root::Local(x), path: seq![] } }

/// Place-walk cursor: still at a location (`L`), or inside a `Shr` snapshot (`V`).
pub enum Cur { L(Loc), V(Val) }

pub open spec fn descend(c: Cur, e: PE) -> Cur {
    match c {
        Cur::L(l) => Cur::L(Loc { root: l.root, path: l.path.push(e) }),
        Cur::V(v) => Cur::V(get(v, e)),
    }
}

/// One projection. `Deref` follows a `Mut` (switching root and path) or enters a `Shr`
/// snapshot; `Index(x)` reads local `x` as an Int and emits `Idx`.
pub open spec fn step(fr: Frame, c: Cur, p: Proj) -> (Cur, Seq<Event>) {
    match p {
        Proj::Deref => {
            let v = match c { Cur::L(l) => read_loc(fr, l), Cur::V(v) => v };
            (match v {
                Val::Mut(l2) => match c { Cur::L(_) => Cur::L(l2), Cur::V(_) => Cur::V(Val::Unit) },
                Val::Shr(b) => Cur::V(*b),
                _ => Cur::V(Val::Unit),
            }, seq![])
        },
        Proj::Field(i) => (descend(c, PE::Field(i as nat)), seq![]),
        Proj::Index(x) => {
            let i = as_int(read_loc(fr, local_loc(x as nat)));
            (descend(c, PE::Index(i as nat)), seq![Event::Idx(i)])
        },
        Proj::ConstIndex(k) => (descend(c, PE::Index(k as nat)), seq![]),
        Proj::Downcast(k) => (descend(c, PE::Variant(k as nat)), seq![]),
    }
}

pub open spec fn walk(fr: Frame, ps: Seq<Proj>, k: nat, c: Cur) -> (Cur, Seq<Event>)
    decreases ps.len() - k when k <= ps.len()
{
    if k == ps.len() {
        (c, seq![])
    } else {
        let (c1, e1) = step(fr, c, ps[k as int]);
        let (c2, e2) = walk(fr, ps, k + 1, c1);
        (c2, e1 + e2)
    }
}

pub open spec fn place_walk(fr: Frame, pl: Place) -> (Cur, Seq<Event>) {
    walk(fr, pl.proj@, 0, Cur::L(local_loc(pl.local as nat)))
}

pub open spec fn read_place(fr: Frame, pl: Place) -> (Val, Seq<Event>) {
    let (c, e) = place_walk(fr, pl);
    (match c { Cur::L(l) => read_loc(fr, l), Cur::V(v) => v }, e)
}

/// `None` through a `Shr` snapshot.
pub open spec fn place_loc(fr: Frame, pl: Place) -> Option<(Loc, Seq<Event>)> {
    match place_walk(fr, pl) {
        (Cur::L(l), e) => Some((l, e)),
        _ => None,
    }
}

/// `pl := v`, with the place's events. A write to a `None` place is a no-op that still emits
/// the place walk's events.
pub open spec fn assign(fr: Frame, pl: Place, v: Val) -> (Frame, Seq<Event>) {
    match place_loc(fr, pl) {
        Some((l, e)) => (write_loc(fr, l, v), e),
        None => (fr, place_walk(fr, pl).1),
    }
}

// ------------------------------------------------------------------ operands and rvalues

pub open spec fn const_val(c: ConstVal) -> Val
    decreases c,
{
    match c {
        ConstVal::Int(n) => Val::Int(n),
        ConstVal::Unit => Val::Unit,
        ConstVal::Arr(cs) => Val::Arr(Seq::new(cs@.len(), |i: int| if 0 <= i < cs@.len() { const_val(cs@[i]) } else { Val::Unit })),
        ConstVal::Shr(b) => Val::Shr(Box::new(const_val(*b))),
        ConstVal::Tup(cs) => Val::Tup(Seq::new(cs@.len(), |i: int| if 0 <= i < cs@.len() { const_val(cs@[i]) } else { Val::Unit })),
        ConstVal::Adt(k, cs) => Val::Adt(k as nat, Seq::new(cs@.len(), |i: int| if 0 <= i < cs@.len() { const_val(cs@[i]) } else { Val::Unit })),
    }
}

pub open spec fn eval_op(fr: Frame, op: Operand) -> (Val, Seq<Event>) {
    match op {
        Operand::Copy(pl) => read_place(fr, pl),
        Operand::Const(_, n) => (Val::Int(n), seq![]),
        Operand::Lit(c) => (const_val(c), seq![]),
    }
}

pub open spec fn op_vals(fr: Frame, ops: Seq<Operand>) -> Seq<Val> {
    Seq::new(ops.len(), |j: int| eval_op(fr, ops[j]).0)
}

/// The operands' events, left to right.
pub open spec fn ops_ev(fr: Frame, ops: Seq<Operand>) -> Seq<Event>
    decreases ops.len(),
{
    if ops.len() == 0 { seq![] } else { ops_ev(fr, ops.drop_last()) + eval_op(fr, ops.last()).1 }
}

/// The elements of an `Arr`, looking through one `Shr`/`Mut`; empty otherwise.
pub open spec fn elems(fr: Frame, v: Val) -> Seq<Val> {
    let t = match v { Val::Shr(b) => *b, Val::Mut(l) => read_loc(fr, l), _ => v };
    match t { Val::Arr(s) => s, _ => seq![] }
}

pub open spec fn eval_rv(fr: Frame, rv: Rvalue) -> (Val, Seq<Event>) {
    match rv {
        Rvalue::Use(op) => eval_op(fr, op),
        Rvalue::Bin(op, ty, a, b) => {
            let (va, ea) = eval_op(fr, a);
            let (vb, eb) = eval_op(fr, b);
            (Val::Int(binop(op, ty, as_int(va), as_int(vb))), ea + eb + op_ev(op, as_int(va), as_int(vb)))
        },
        Rvalue::Un(op, ty, a) => {
            let (va, ea) = eval_op(fr, a);
            (Val::Int(unop(op, ty, as_int(va))), ea)
        },
        Rvalue::Cast(from, to, a) => {
            let (va, ea) = eval_op(fr, a);
            (Val::Int(cast(from, to, as_int(va))), ea)
        },
        Rvalue::Len(pl) => {
            let (v, e) = read_place(fr, pl);
            (Val::Int(elems(fr, v).len() as u128), e)
        },
        Rvalue::Discr(pl) => {
            let (v, e) = read_place(fr, pl);
            (Val::Int(match v { Val::Adt(k, _) => k as u128, _ => 0 }), e)
        },
        Rvalue::Aggregate(kind, ops) => {
            let vs = op_vals(fr, ops@);
            (match kind {
                AggKind::Tuple => Val::Tup(vs),
                AggKind::Array => Val::Arr(vs),
                AggKind::Adt(k) => Val::Adt(k as nat, vs),
            }, ops_ev(fr, ops@))
        },
        Rvalue::Repeat(op, n) => {
            let (v, e) = eval_op(fr, op);
            (Val::Arr(Seq::new(n as nat, |j: int| v)), e)
        },
        Rvalue::RefShr(pl) => {
            let (v, e) = read_place(fr, pl);
            (Val::Shr(Box::new(v)), e)
        },
        Rvalue::RefMut(pl) => match place_loc(fr, pl) {
            Some((l, e)) => (Val::Mut(l), e),
            None => (Val::Unit, place_walk(fr, pl).1),
        },
    }
}

// ------------------------------------------------------------------ statements (1 step each)

/// Events: the rvalue's, then the place's; then the value is written.
pub open spec fn exec_stmt(fr: Frame, s: Stmt) -> (Frame, Seq<Event>) {
    match s {
        Stmt::Assign(pl, rv) => {
            let (v, e1) = eval_rv(fr, rv);
            let (f2, e2) = assign(fr, pl, v);
            (f2, e1 + e2)
        },
        Stmt::SetDiscr(pl, k) => match place_loc(fr, pl) {
            Some((l, e)) => (write_loc(fr, l, match read_loc(fr, l) {
                Val::Adt(_, vs) => Val::Adt(k as nat, vs),
                v => v,
            }), e),
            None => (fr, place_walk(fr, pl).1),
        },
    }
}

pub open spec fn exec_stmts(ss: Seq<Stmt>, k: nat, fr: Frame) -> (Frame, Seq<Event>)
    decreases ss.len() - k when k <= ss.len()
{
    if k == ss.len() {
        (fr, seq![])
    } else {
        let (f1, e1) = exec_stmt(fr, ss[k as int]);
        let (f2, e2) = exec_stmts(ss, k + 1, f1);
        (f2, e1 + e2)
    }
}

// ------------------------------------------------------------------ intrinsics

/// Appends `xs` to the `Arr` that `m` (a `Mut`) targets; `None` past `USIZE_MAX` (2^64 − 1) elements.
pub open spec fn grow(fr: Frame, m: Val, xs: Seq<Val>) -> Option<Frame> {
    match m {
        Val::Mut(l) => match read_loc(fr, l) {
            Val::Arr(s) => if s.len() + xs.len() > USIZE_MAX { None } else { Some(write_loc(fr, l, Val::Arr(s + xs))) },
            _ => Some(fr),
        },
        _ => Some(fr),
    }
}

/// Cuts the `Arr` that `m` (a `Mut`) targets to its first `n` elements when `n <= len` (`Vec::truncate`); else unchanged.
pub open spec fn cut(fr: Frame, m: Val, n: u128) -> Frame {
    match m {
        Val::Mut(l) => match read_loc(fr, l) {
            Val::Arr(s) => if (n as nat) <= s.len() { write_loc(fr, l, Val::Arr(s.take(n as int))) } else { fr },
            _ => fr,
        },
        _ => fr,
    }
}

/// `n` copies of `x` (`vec::from_elem`'s elements).
pub open spec fn fill(x: Val, n: nat) -> Seq<Val> { Seq::new(n, |_i: int| x) }

/// `VecFromElem`'s effect: `n` copies of the element, after `Cond(elem)` (the body's zero test) and `Alloc(n)`; `None`
/// past `USIZE_MAX`. Closed with its definition as `lemma_eff_from_elem`'s ensures (as `eff_truncate`; FD-6's `eff_*`
/// shape), so that unfolding `intr_eff` for another intrinsic does not unfold it.
pub closed spec fn eff_from_elem(fr: Frame, vs: Seq<Val>) -> Option<(Frame, Val, Seq<Event>)> {
    let (x, n) = (as_int(nth(vs, 0)), as_int(nth(vs, 1)));
    if (n as nat) > USIZE_MAX { None } else { Some((fr, Val::Arr(fill(nth(vs, 0), n as nat)), seq![Event::Cond(x), Event::Alloc(n)])) }
}

pub proof fn lemma_eff_from_elem(fr: Frame, vs: Seq<Val>)
    ensures eff_from_elem(fr, vs) == ({
        let (x, n) = (as_int(nth(vs, 0)), as_int(nth(vs, 1)));
        if (n as nat) > USIZE_MAX { None } else { Some((fr, Val::Arr(fill(nth(vs, 0), n as nat)), seq![Event::Cond(x), Event::Alloc(n)])) }
    }),
{
}

/// `VecTruncate`'s effect: the target cut to `n`, no event.
pub closed spec fn eff_truncate(fr: Frame, vs: Seq<Val>) -> Option<(Frame, Val, Seq<Event>)> {
    Some((cut(fr, nth(vs, 0), as_int(nth(vs, 1))), Val::Unit, seq![]))
}

pub proof fn lemma_eff_truncate(fr: Frame, vs: Seq<Val>)
    ensures eff_truncate(fr, vs) == Some((cut(fr, nth(vs, 0), as_int(nth(vs, 1))), Val::Unit, seq![])),
{
}

/// `vec::from_elem`'s measured path (H-A's method, ctmir's step rule): 83 steps for `elem == 0` (the zeroed
/// allocation), 102 otherwise (`with_capacity_in` and `write_bytes`), plus `n` for the fill (Task 15 ruling R8);
/// `n == 0` is over-counted. `n` past `USIZE_MAX` is a panic, where the charge is moot.
pub closed spec fn cost_from_elem(fr: Frame, vs: Seq<Val>) -> nat {
    let n = as_int(nth(vs, 1));
    (if as_int(nth(vs, 0)) == 0 { 83nat } else { 102nat }) + if (n as nat) <= USIZE_MAX { n as nat } else { 0 }
}

pub proof fn lemma_cost_from_elem(fr: Frame, vs: Seq<Val>)
    ensures cost_from_elem(fr, vs) == ({
        let n = as_int(nth(vs, 1));
        (if as_int(nth(vs, 0)) == 0 { 83nat } else { 102nat }) + if (n as nat) <= USIZE_MAX { n as nat } else { 0 }
    }),
{
}

/// `Vec::truncate`'s measured path: 15 steps when it cuts (`n <= len`), 5 when it returns at once.
pub closed spec fn cost_truncate(fr: Frame, vs: Seq<Val>) -> nat {
    if (as_int(nth(vs, 1)) as nat) <= elems(fr, nth(vs, 0)).len() { 15 } else { 5 }
}

pub proof fn lemma_cost_truncate(fr: Frame, vs: Seq<Val>)
    ensures cost_truncate(fr, vs) == if (as_int(nth(vs, 1)) as nat) <= elems(fr, nth(vs, 0)).len() { 15nat } else { 5nat },
{
}

/// The intrinsic's effect on the frame, its result value and its own events. Each arm is its own closed spec (`eff_*`)
/// with its definition as the ensures of `lemma_eff_*`: a proof unfolds only the arms it uses, by calling their lemmas,
/// and no other module's SMT context holds an arm's definition. A new intrinsic adds one arm here and its own pair.
pub open spec fn intr_eff(k: Intrinsic, fr: Frame, vs: Seq<Val>) -> Option<(Frame, Val, Seq<Event>)> {
    match k {
        Intrinsic::Declassify => eff_declassify(fr, vs),
        Intrinsic::GhostUnit => eff_ghost_unit(fr, vs),
        Intrinsic::VecNew => eff_vec_new(fr, vs),
        Intrinsic::VecWithCapacity => eff_with_capacity(fr, vs),
        Intrinsic::VecFromElem => eff_from_elem(fr, vs),
        Intrinsic::VecTruncate => eff_truncate(fr, vs),
        Intrinsic::VecPush => eff_push(fr, vs),
        Intrinsic::VecExtendFromSlice => eff_extend(fr, vs),
        Intrinsic::VecAsSlice | Intrinsic::ArrayAsSlice => eff_as_slice(fr, vs),
        Intrinsic::VecLen => eff_vec_len(fr, vs),
        Intrinsic::VecSet => eff_vec_set(fr, vs),
        Intrinsic::VecIndex => eff_vec_index(fr, vs),
        Intrinsic::SliceSubrange => eff_subrange(fr, vs),
        Intrinsic::SliceToVec => eff_to_vec(fr, vs),
        Intrinsic::Wrapping(op, ty) => eff_wrapping(op, ty, fr, vs),
        Intrinsic::BoxNew => eff_box_new(fr, vs),
        Intrinsic::BoxDrop => eff_ghost_unit(fr, vs),
    }
}

/// A `Box` is its contents by value, as a one-field `Adt`: no heap, no event (its size is its type's).
pub closed spec fn eff_box_new(fr: Frame, vs: Seq<Val>) -> Option<(Frame, Val, Seq<Event>)> { Some((fr, Val::Adt(0, seq![nth(vs, 0)]), seq![])) }

pub proof fn lemma_eff_box_new(fr: Frame, vs: Seq<Val>)
    ensures eff_box_new(fr, vs) == Some((fr, Val::Adt(0, seq![nth(vs, 0)]), seq![])),
{
}

pub closed spec fn eff_declassify(fr: Frame, vs: Seq<Val>) -> Option<(Frame, Val, Seq<Event>)> { Some((fr, nth(vs, 0), seq![Event::Declass(nth(vs, 0))])) }

pub proof fn lemma_eff_declassify(fr: Frame, vs: Seq<Val>)
    ensures eff_declassify(fr, vs) == Some((fr, nth(vs, 0), seq![Event::Declass(nth(vs, 0))])),
{
}

pub closed spec fn eff_ghost_unit(fr: Frame, vs: Seq<Val>) -> Option<(Frame, Val, Seq<Event>)> { Some((fr, Val::Unit, seq![])) }

pub proof fn lemma_eff_ghost_unit(fr: Frame, vs: Seq<Val>)
    ensures eff_ghost_unit(fr, vs) == Some((fr, Val::Unit, seq![])),
{
}

pub closed spec fn eff_vec_new(fr: Frame, vs: Seq<Val>) -> Option<(Frame, Val, Seq<Event>)> { Some((fr, Val::Arr(seq![]), seq![])) }

pub proof fn lemma_eff_vec_new(fr: Frame, vs: Seq<Val>)
    ensures eff_vec_new(fr, vs) == Some((fr, Val::Arr(seq![]), seq![])),
{
}

pub closed spec fn eff_with_capacity(fr: Frame, vs: Seq<Val>) -> Option<(Frame, Val, Seq<Event>)> { Some((fr, Val::Arr(seq![]), seq![Event::Alloc(as_int(nth(vs, 0)))])) }

pub proof fn lemma_eff_with_capacity(fr: Frame, vs: Seq<Val>)
    ensures eff_with_capacity(fr, vs) == Some((fr, Val::Arr(seq![]), seq![Event::Alloc(as_int(nth(vs, 0)))])),
{
}

pub closed spec fn eff_push(fr: Frame, vs: Seq<Val>) -> Option<(Frame, Val, Seq<Event>)> {
    match grow(fr, nth(vs, 0), seq![nth(vs, 1)]) {
        Some(f) => Some((f, Val::Unit, seq![])),
        None => None,
    }
}

pub proof fn lemma_eff_push(fr: Frame, vs: Seq<Val>)
    ensures eff_push(fr, vs) == ({
        match grow(fr, nth(vs, 0), seq![nth(vs, 1)]) {
            Some(f) => Some((f, Val::Unit, seq![])),
            None => None,
        }
    }),
{
}

pub closed spec fn eff_extend(fr: Frame, vs: Seq<Val>) -> Option<(Frame, Val, Seq<Event>)> {
    match grow(fr, nth(vs, 0), elems(fr, nth(vs, 1))) {
        Some(f) => Some((f, Val::Unit, seq![])),
        None => None,
    }
}

pub proof fn lemma_eff_extend(fr: Frame, vs: Seq<Val>)
    ensures eff_extend(fr, vs) == ({
        match grow(fr, nth(vs, 0), elems(fr, nth(vs, 1))) {
            Some(f) => Some((f, Val::Unit, seq![])),
            None => None,
        }
    }),
{
}

pub closed spec fn eff_as_slice(fr: Frame, vs: Seq<Val>) -> Option<(Frame, Val, Seq<Event>)> { Some((fr, nth(vs, 0), seq![])) }

pub proof fn lemma_eff_as_slice(fr: Frame, vs: Seq<Val>)
    ensures eff_as_slice(fr, vs) == Some((fr, nth(vs, 0), seq![])),
{
}

pub closed spec fn eff_vec_len(fr: Frame, vs: Seq<Val>) -> Option<(Frame, Val, Seq<Event>)> { Some((fr, Val::Int(elems(fr, nth(vs, 0)).len() as u128), seq![])) }

pub proof fn lemma_eff_vec_len(fr: Frame, vs: Seq<Val>)
    ensures eff_vec_len(fr, vs) == Some((fr, Val::Int(elems(fr, nth(vs, 0)).len() as u128), seq![])),
{
}

pub closed spec fn eff_vec_set(fr: Frame, vs: Seq<Val>) -> Option<(Frame, Val, Seq<Event>)> {
    let i = as_int(nth(vs, 1));
    let f = match nth(vs, 0) {
        Val::Mut(l) => write_loc(fr, Loc { root: l.root, path: l.path.push(PE::Index(i as nat)) }, nth(vs, 2)),
        _ => fr,
    };
    Some((f, Val::Unit, seq![Event::Idx(i)]))
}

pub proof fn lemma_eff_vec_set(fr: Frame, vs: Seq<Val>)
    ensures eff_vec_set(fr, vs) == ({
        let i = as_int(nth(vs, 1));
        let f = match nth(vs, 0) {
            Val::Mut(l) => write_loc(fr, Loc { root: l.root, path: l.path.push(PE::Index(i as nat)) }, nth(vs, 2)),
            _ => fr,
        };
        Some((f, Val::Unit, seq![Event::Idx(i)]))
    }),
{
}

pub closed spec fn eff_vec_index(fr: Frame, vs: Seq<Val>) -> Option<(Frame, Val, Seq<Event>)> {
    let i = as_int(nth(vs, 1));
    Some((fr, Val::Shr(Box::new(nth(elems(fr, nth(vs, 0)), i as nat))), seq![Event::Idx(i)]))
}

pub proof fn lemma_eff_vec_index(fr: Frame, vs: Seq<Val>)
    ensures eff_vec_index(fr, vs) == ({
        let i = as_int(nth(vs, 1));
        Some((fr, Val::Shr(Box::new(nth(elems(fr, nth(vs, 0)), i as nat))), seq![Event::Idx(i)]))
    }),
{
}

pub closed spec fn eff_subrange(fr: Frame, vs: Seq<Val>) -> Option<(Frame, Val, Seq<Event>)> {
    let s = elems(fr, nth(vs, 0));
    let (lo, hi) = (as_int(nth(vs, 1)), as_int(nth(vs, 2)));
    let h = if (hi as nat) < s.len() { hi as int } else { s.len() as int };
    let l = if (lo as int) < h { lo as int } else { h };
    Some((fr, Val::Shr(Box::new(Val::Arr(s.subrange(l, h)))), seq![Event::Range(lo, hi)]))
}

pub proof fn lemma_eff_subrange(fr: Frame, vs: Seq<Val>)
    ensures eff_subrange(fr, vs) == ({
        let s = elems(fr, nth(vs, 0));
        let (lo, hi) = (as_int(nth(vs, 1)), as_int(nth(vs, 2)));
        let h = if (hi as nat) < s.len() { hi as int } else { s.len() as int };
        let l = if (lo as int) < h { lo as int } else { h };
        Some((fr, Val::Shr(Box::new(Val::Arr(s.subrange(l, h)))), seq![Event::Range(lo, hi)]))
    }),
{
}

pub closed spec fn eff_to_vec(fr: Frame, vs: Seq<Val>) -> Option<(Frame, Val, Seq<Event>)> {
    let s = elems(fr, nth(vs, 0));
    if s.len() > USIZE_MAX { None } else { Some((fr, Val::Arr(s), seq![])) }
}

pub proof fn lemma_eff_to_vec(fr: Frame, vs: Seq<Val>)
    ensures eff_to_vec(fr, vs) == ({
        let s = elems(fr, nth(vs, 0));
        if s.len() > USIZE_MAX { None } else { Some((fr, Val::Arr(s), seq![])) }
    }),
{
}

pub closed spec fn eff_wrapping(op: BinOp, ty: IntTy, fr: Frame, vs: Seq<Val>) -> Option<(Frame, Val, Seq<Event>)> {
    let (a, b) = (as_int(nth(vs, 0)), as_int(nth(vs, 1)));
    Some((fr, Val::Int(binop(op, ty, a, b)), op_ev(op, a, b)))
}

pub proof fn lemma_eff_wrapping(op: BinOp, ty: IntTy, fr: Frame, vs: Seq<Val>)
    ensures eff_wrapping(op, ty, fr, vs) == ({
        let (a, b) = (as_int(nth(vs, 0)), as_int(nth(vs, 1)));
        Some((fr, Val::Int(binop(op, ty, a, b)), op_ev(op, a, b)))
    }),
{
}

/// Steps beyond the terminator's 1. Each non-zero arm is its own closed spec (`cost_*`, unfolded by `lemma_cost_*`).
pub open spec fn intr_cost(k: Intrinsic, fr: Frame, args: Seq<Operand>) -> nat {
    let vs = op_vals(fr, args);
    match k {
        Intrinsic::VecExtendFromSlice => cost_extend(fr, vs),
        Intrinsic::SliceToVec => cost_to_vec(fr, vs),
        Intrinsic::VecFromElem => cost_from_elem(fr, vs),
        Intrinsic::VecTruncate => cost_truncate(fr, vs),
        // the measured release paths of `Box::new` and `<Box<T> as Drop>::drop`, by `cost_from_elem`'s method; a
        // zero-sized `T` allocates nothing and is over-counted
        Intrinsic::BoxNew => 42,
        Intrinsic::BoxDrop => 23,
        _ => 0,
    }
}

pub closed spec fn cost_extend(fr: Frame, vs: Seq<Val>) -> nat { elems(fr, nth(vs, 1)).len() }

pub proof fn lemma_cost_extend(fr: Frame, vs: Seq<Val>)
    ensures cost_extend(fr, vs) == elems(fr, nth(vs, 1)).len(),
{
}

pub closed spec fn cost_to_vec(fr: Frame, vs: Seq<Val>) -> nat { elems(fr, nth(vs, 0)).len() }

pub proof fn lemma_cost_to_vec(fr: Frame, vs: Seq<Val>)
    ensures cost_to_vec(fr, vs) == elems(fr, nth(vs, 0)).len(),
{
}

/// Events: the args', then the intrinsic's, then the dst place's.
pub open spec fn exec_intr(k: Intrinsic, fr: Frame, args: Seq<Operand>, dst: Place) -> Option<(Frame, Seq<Event>, nat)> {
    match intr_eff(k, fr, op_vals(fr, args)) {
        Some((f1, r, ie)) => {
            let (f2, de) = assign(f1, dst, r);
            Some((f2, ops_ev(fr, args) + ie + de, intr_cost(k, fr, args)))
        },
        None => None,
    }
}

// ------------------------------------------------------------------ calls

/// The callee frame (`[Unit] + args + Unit...`, each top-level `Mut(loc)` arg `j` replaced by
/// `Mut(Slot(j), [])` with `slots[j] := read(loc)`), the write-back loc per parameter, and the
/// arg events.
pub open spec fn call_enter(p: Program, g: nat, fr: Frame, args: Seq<Operand>) -> (Frame, Seq<Option<Loc>>, Seq<Event>) {
    let vs = op_vals(fr, args);
    let n = if g < p.fns@.len() { p.fns@[g as int].locals@.len() } else { 0 };
    let locals = Seq::new(n, |i: int|
        if 1 <= i <= vs.len() {
            match vs[i - 1] { Val::Mut(_) => Val::Mut(Loc { root: Root::Slot((i - 1) as nat), path: seq![] }), v => v }
        } else { Val::Unit });
    let slots = Seq::new(vs.len(), |j: int| match vs[j] { Val::Mut(l) => read_loc(fr, l), _ => Val::Unit });
    let wb = Seq::new(vs.len(), |j: int| match vs[j] { Val::Mut(l) => Some(l), _ => None });
    (callee_frame(fr, locals, slots), wb, ops_ev(fr, args))
}

/// Writes back slots `0..wb.len()` to their locs, in caller order.
pub open spec fn write_back(fr: Frame, slots: Seq<Val>, wb: Seq<Option<Loc>>) -> Frame
    decreases wb.len(),
{
    if wb.len() == 0 {
        fr
    } else {
        let f1 = write_back(fr, slots, wb.drop_last());
        match wb.last() {
            Some(l) => write_loc(f1, l, nth(slots, (wb.len() - 1) as nat)),
            None => f1,
        }
    }
}

/// The event of a call of a fn marked `mk` on argument values `vs`: `Tick(k)` with `k` the second argument (the first
/// is the erased `Tracked` budget), `Mint`, or none. Closed (its definition is `lemma_mark_ev`'s ensures), so no other
/// module's context unfolds it at every call.
pub closed spec fn mark_ev(mk: Mark, vs: Seq<Val>) -> Seq<Event> {
    match mk {
        Mark::Plain => seq![],
        Mark::Tick => seq![Event::Tick(as_int(nth(vs, 1)))],
        Mark::Mint => seq![Event::Mint],
    }
}

pub proof fn lemma_mark_ev(mk: Mark, vs: Seq<Val>)
    ensures mark_ev(mk, vs) == (match mk {
        Mark::Plain => Seq::<Event>::empty(),
        Mark::Tick => seq![Event::Tick(as_int(nth(vs, 1)))],
        Mark::Mint => seq![Event::Mint],
    }),
{
}

/// The event a call of fn `g` emits before its body's events (Task 16 F1).
pub open spec fn call_ev(p: Program, g: nat, fr: Frame, args: Seq<Operand>) -> Seq<Event> {
    mark_ev(if g < p.fns@.len() { p.fns@[g as int].mark } else { Mark::Plain }, op_vals(fr, args))
}

/// `call_ev` unfolded (`lemma_mark_ev` at the callee's mark).
pub proof fn lemma_call_ev(p: Program, g: nat, fr: Frame, args: Seq<Operand>)
    ensures call_ev(p, g, fr, args) == (match (if g < p.fns@.len() { p.fns@[g as int].mark } else { Mark::Plain }) {
        Mark::Plain => Seq::<Event>::empty(),
        Mark::Tick => seq![Event::Tick(as_int(nth(op_vals(fr, args), 1)))],
        Mark::Mint => seq![Event::Mint],
    }),
{
    lemma_mark_ev(if g < p.fns@.len() { p.fns@[g as int].mark } else { Mark::Plain }, op_vals(fr, args));
}

/// Write-back, then `dst := callee.locals[0]`.
pub open spec fn call_leave(fr: Frame, callee: Frame, wb: Seq<Option<Loc>>, dst: Place) -> (Frame, Seq<Event>) {
    assign(write_back(fr, callee.slots, wb), dst, nth(callee.locals, 0))
}

// ------------------------------------------------------------------ runs

/// First target whose value is `v`, else `otherwise`.
pub open spec fn switch_target(ts: Seq<(u128, usize)>, k: nat, v: u128, otherwise: usize) -> usize
    decreases ts.len() - k when k <= ts.len()
{
    if k == ts.len() { otherwise } else if ts[k as int].0 == v { ts[k as int].1 } else { switch_target(ts, k + 1, v, otherwise) }
}

/// Runs block `b` of fn `f`. Each block transition and each call consumes 1 fuel. Steps: one
/// per statement and terminator, plus callee steps and intrinsic costs.
pub open spec fn run_from(p: Program, f: nat, b: nat, fr: Frame, fuel: nat) -> Res
    decreases fuel,
{
    if fuel == 0 || f >= p.fns@.len() || b >= p.fns@[f as int].blocks@.len() {
        None
    } else {
        let blk = p.fns@[f as int].blocks@[b as int];
        let (f1, t1) = exec_stmts(blk.stmts@, 0, fr);
        let n1 = blk.stmts@.len() + 1;
        let fuel1 = (fuel - 1) as nat;
        match blk.term {
            Term::Goto(b2) => match run_from(p, f, b2 as nat, f1, fuel1) {
                Some((f2, t2, n2)) => Some((f2, t1 + t2, n1 + n2)),
                None => None,
            },
            Term::Switch(op, ts, otherwise) => {
                let (v, e) = eval_op(f1, op);
                let pre = t1 + e + seq![Event::Cond(as_int(v))];
                match run_from(p, f, switch_target(ts@, 0, as_int(v), otherwise) as nat, f1, fuel1) {
                    Some((f2, t2, n2)) => Some((f2, pre + t2, n1 + n2)),
                    None => None,
                }
            },
            Term::Assert(op, expected, b2) => {
                let (v, e) = eval_op(f1, op);
                let pre = t1 + e + seq![Event::Cond(as_int(v))];
                if (as_int(v) != 0) == expected {
                    match run_from(p, f, b2 as nat, f1, fuel1) {
                        Some((f2, t2, n2)) => Some((f2, pre + t2, n1 + n2)),
                        None => None,
                    }
                } else {
                    None
                }
            },
            Term::Return => Some((f1, t1, n1)),
            Term::Abort => None,
            Term::Call(Callee::Fn(g), args, dst, next) => {
                let (cf, wb, ae) = call_enter(p, g as nat, f1, args@);
                match run_from(p, g as nat, 0, cf, fuel1) {
                    Some((cf2, ct, cn)) => {
                        let (f2, de) = call_leave(f1, cf2, wb, dst);
                        let pre = t1 + ae + call_ev(p, g as nat, f1, args@) + ct + de;
                        match run_from(p, f, next as nat, f2, fuel1) {
                            Some((f3, t3, n3)) => Some((f3, pre + t3, n1 + cn + n3)),
                            None => None,
                        }
                    },
                    None => None,
                }
            },
            Term::Call(Callee::Intr(k), args, dst, next) => match exec_intr(k, f1, args@, dst) {
                Some((f2, e, x)) => {
                    let pre = t1 + e;
                    match run_from(p, f, next as nat, f2, fuel1) {
                        Some((f3, t3, n3)) => Some((f3, pre + t3, n1 + x + n3)),
                        None => None,
                    }
                },
                None => None,
            },
        }
    }
}

pub open spec fn run_fn(p: Program, f: nat, fr: Frame, fuel: nat) -> Res {
    run_from(p, f, 0, fr, fuel)
}

/// The entry frame the theorems quantify over: `Mut(Slot(j), [])` in local `1 + j` for every
/// `Ty::Mut` parameter (ignoring `args[j]`), `args[j]` in the other parameter locals, `Unit`
/// elsewhere, and `slots` as the slots. Built from scratch (`mk_frame`): a root's entry has no caller. With CT-H's heap
/// (H-C), the entry heap is a parameter the claims quantify over under `heap_ok` (CT-H Q2 ruling), not a default heap.
pub open spec fn init_entry(p: Program, f: nat, args: Seq<Val>, slots: Seq<Val>) -> Frame {
    let body = p.fns@[f as int];
    if f >= p.fns@.len() { mk_frame(seq![], slots) } else {
        mk_frame(Seq::new(body.locals@.len(), |i: int|
            if 1 <= i <= body.nargs {
                if body.locals@[i] is Mut { Val::Mut(Loc { root: Root::Slot((i - 1) as nat), path: seq![] }) }
                else { nth(args, (i - 1) as nat) }
            } else { Val::Unit }), slots)
    }
}

} // verus!
