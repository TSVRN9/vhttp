//! **Labels of one run** (the second half of the secret-reach theorem over `sem_eff`): what each byte of each object may hold, as a
//! certificate says it. This file is what a certificate means for values and memory, and how labels move; no proof.
//!
//! An object is in a *region*, for its life. A region gives each offset a cell: `N`, a public number; `W`, public, and a pointer there
//! goes to region 0, the *world*, all of whose bytes are `W`; `P(d, k)`, public, byte `k` of a pointer to where `d` says; `S`, anything, maybe
//! a secret; `K(v)`, the public number `v`, over which only `v` is written. So `S` is above every cell, and `N` below all but `K`. A region either gives a cell to each byte of its objects or repeats, for
//! arrays and for blocks of unknown length. Pointers carry no bounds in `sem_eff`, so one moved by an unknown amount may be anywhere in its object
//! that the step allows: a secret beside public bytes that are sliced fails the check, which is a rule on the source.
#[allow(unused_imports)]
use crate::leak_val::*;
#[allow(unused_imports)]
use crate::mir::*;
#[cfg(verus_keep_ghost)]
use crate::sem::{adt_row, layout, offs_of, rigid, tfuel};
#[allow(unused_imports)]
use crate::sem_eff::*;
#[cfg(verus_keep_ghost)]
use crate::sem_eff_ty::*;
use vstd::prelude::*;

verus! {

// ------------------------------------------------------------------ the certificate

/// Where a pointer may go: in an object of region `reg`, at an offset `x` (modulo the region's length if it repeats) with
/// `lo <= x < hi` and `x == lo` modulo `st`.
#[derive(Clone, Copy)]
pub struct Pd { pub reg: usize, pub lo: usize, pub hi: usize, pub st: usize }

#[allow(inconsistent_fields)]
#[derive(Clone, Copy)]
pub enum Cell { N, W, S, P(Pd, u8), K(u8) }

pub struct Reg { pub rep: bool, pub cells: Vec<Cell> }

/// A block's end: the instance it calls, if it calls or drops, and the region of the block a `Leaf::Alloc` or `Realloc` makes.
#[derive(Clone, Copy)]
pub struct Site { pub q: usize, pub reg: usize }

/// A fn at one labelling of its locals: `insts[j]`, their regions, its blocks' ends. `hot`: a fn whose reads are secret is on the stack.
pub struct Qi { pub j: usize, pub hot: bool, pub ls: Vec<usize>, pub at: Vec<Site> }

/// `wq[j]`: the instance of `insts[j]` where everything is public, for calls through a pointer; `qs.len()` or more if there is none.
pub struct Cert { pub regs: Vec<Reg>, pub qs: Vec<Qi>, pub wq: Vec<usize> }

pub type Cs = Seq<Cell>;

// ------------------------------------------------------------------ cells

pub open spec fn cls(c: Cell) -> Cb { match c { Cell::N => Cb::N, Cell::K(_) => Cb::N, Cell::S => Cb::S, _ => Cb::D } }

pub open spec fn clss(l: Cs) -> Seq<Cb> { Seq::new(l.len(), |i: int| cls(l[i])) }

/// Region 0's pointers.
pub open spec fn wd() -> Pd { Pd { reg: 0, lo: 0, hi: 1, st: 1 } }

pub open spec fn fill(c: Cell, n: nat) -> Cs { Seq::new(n, |_i: int| c) }

/// A pointer word.
pub open spec fn pw(d: Pd) -> Cs { if d.reg == 0 { fill(Cell::W, 8) } else { Seq::new(8, |i: int| Cell::P(d, i as u8)) } }

/// A pointer word from `w`.
pub open spec fn full(l: Cs, w: int, d: Pd) -> bool { 0 <= w && w + 8 <= l.len() && forall|j: int| 0 <= j < 8 ==> #[trigger] l[w + j] == Cell::P(d, j as u8) }

/// If byte `i` is a pointer's, all of the word is in `l`.
pub open spec fn whole(l: Cs, i: int) -> bool { l[i] matches Cell::P(d, k) ==> k < 8 && full(l, i - k, d) }

/// Pointer words are complete.
pub open spec fn wf(l: Cs) -> bool { forall|i: int| 0 <= i < l.len() ==> #[trigger] whole(l, i) }

/// What is left of a pointer word cut in two is no more known.
pub open spec fn mend(l: Cs) -> Cs { Seq::new(l.len(), |i: int| if whole(l, i) { l[i] } else { Cell::S }) }

/// A number's cell.
pub open spec fn isn(c: Cell) -> bool { c is N || c is K }

/// Cells that take any number.
pub open spec fn nok(l: Cs) -> bool { forall|i: int| 0 <= i < l.len() ==> !((#[trigger] l[i]) is K) }

pub open spec fn allk(l: Cs) -> bool { forall|i: int| 0 <= i < l.len() ==> (#[trigger] l[i]) is K }

/// The least cell above both.
pub open spec fn cjoin(c: Cell, d: Cell) -> Cell { if c == d { c } else if isn(d) { if isn(c) { Cell::N } else { c } } else if isn(c) { d } else { Cell::S } }

pub open spec fn nos(l: Cs) -> bool { forall|i: int| 0 <= i < l.len() ==> !((#[trigger] l[i]) is S) }

pub open spec fn alnn(l: Cs) -> bool { forall|i: int| 0 <= i < l.len() ==> isn(#[trigger] l[i]) }

/// No part of a pointer out of the world.
pub open spec fn pubw(l: Cs) -> bool { forall|i: int| 0 <= i < l.len() ==> isn(#[trigger] l[i]) || l[i] is W }

pub open spec fn csub(l: Cs, o: nat, n: nat) -> Cs { l.subrange(o as int, (o + n) as int) }

/// `v` laid over `l` from `o`.
pub open spec fn cover(l: Cs, o: nat, v: Cs) -> Cs { Seq::new(l.len(), |i: int| if o <= i < o + v.len() { v[i - o] } else { l[i] }) }

// ------------------------------------------------------------------ where pointers go

pub open spec fn pin(d: Pd, x: int) -> bool { d.lo <= x < d.hi && (x - d.lo) % (d.st as int) == 0 }

/// The offset that decides the cell.
pub open spec fn pos(r: Reg, x: int) -> int { if r.rep { x % (r.cells@.len() as int) } else { x } }

/// The end of the offsets, one past the end of an object included.
pub open spec fn top(r: Reg) -> nat { if r.rep { r.cells@.len() } else { r.cells@.len() + 1 } }

/// `d` in a certificate: its region is there, and it stays in it.
pub open spec fn pd_ok(c: Cert, d: Pd) -> bool { d.reg < c.regs@.len() && d.st > 0 && d.lo < d.hi && d.hi <= top(c.regs@[d.reg as int]) }

/// All of `a` is in `d`.
pub open spec fn ple(a: Pd, d: Pd) -> bool { a.st > 0 && d.st > 0 && a.reg == d.reg && d.lo <= a.lo && a.hi <= d.hi && (a.lo - d.lo) % (d.st as int) == 0 && (a.hi == a.lo + 1 || a.st % d.st == 0) }

pub open spec fn mk(reg: usize, lo: nat, hi: nat, st: nat) -> Pd { Pd { reg, lo: lo as usize, hi: hi as usize, st: st as usize } }

/// Anywhere in the region, at `lo` modulo `g`.
pub open spec fn smear(r: Reg, d: Pd, g: nat) -> Pd {
    if g == 0 || g > top(r) || r.rep && r.cells@.len() % g != 0 { mk(d.reg, 0, top(r), 1) }
    else if d.lo as nat % g + g >= top(r) { mk(d.reg, d.lo as nat % g, d.lo as nat % g + 1, 1) }
    else { mk(d.reg, d.lo as nat % g, top(r), g) }
}

/// A pointer moved by `x` bytes.
pub open spec fn padd(r: Reg, d: Pd, x: nat) -> Pd {
    if x == 0 { d }
    else if !r.rep { if d.hi + x <= top(r) { mk(d.reg, (d.lo + x) as nat, (d.hi + x) as nat, d.st as nat) } else { smear(r, d, 1) } }
    else if d.hi == d.lo + 1 { let y = (d.lo + x) % (r.cells@.len() as int); mk(d.reg, y as nat, (y + 1) as nat, 1) }
    else if x % (d.st as nat) == 0 { smear(r, d, d.st as nat) } else { smear(r, d, 1) }
}

/// The step of `d` moved by multiples of `z`.
pub open spec fn cstep(d: Pd, z: nat) -> nat { if z == 0 { 1 } else if d.hi == d.lo + 1 || d.st as nat % z == 0 { z } else if z % (d.st as nat) == 0 { d.st as nat } else { 1 } }

/// A pointer moved by some multiple of `z` bytes: by one of the first `n`, if that is known.
pub open spec fn pstep(r: Reg, d: Pd, z: nat, n: Option<nat>) -> Pd {
    if z == 0 || n == Some(1nat) { d }
    else if n is Some && n->Some_0 > 0 && !r.rep && z <= top(r) && d.hi + (n->Some_0 - 1) * z <= top(r) { mk(d.reg, d.lo as nat, (d.hi + (n->Some_0 - 1) * z) as nat, cstep(d, z)) }
    else { smear(r, d, cstep(d, z)) }
}

// ------------------------------------------------------------------ memory

pub open spec fn cat(r: Reg, x: int) -> Cell {
    let i = pos(r, x);
    if 0 <= i < r.cells@.len() { r.cells@[i] } else { Cell::S }
}

/// The cells of `n` bytes from `x`.
pub open spec fn cut(r: Reg, x: int, n: nat) -> Cs { Seq::new(n, |i: int| cat(r, x + i)) }

/// `n` bytes from `x` may be in one object.
pub open spec fn roomy(r: Reg, x: int, n: nat) -> bool { r.rep || x + n <= r.cells@.len() }

/// **A region in a certificate**: not empty if it repeats, complete words also where it starts again, pointers that stay in their regions.
pub open spec fn reg_ok(c: Cert, r: Reg) -> bool {
    &&& r.rep ==> r.cells@.len() > 0
    &&& r.cells@.len() < usize::MAX
    &&& wf(r.cells@)
    &&& forall|i: int| 0 <= i < r.cells@.len() ==> ((#[trigger] r.cells@[i]) matches Cell::P(d, _) ==> d.reg != 0 && pd_ok(c, d))
}

pub open spec fn regs_ok(c: Cert) -> bool {
    &&& c.regs@.len() > 0 && c.regs@[0].rep && c.regs@[0].cells@ == seq![Cell::W]
    &&& forall|k: int| 0 <= k < c.regs@.len() ==> #[trigger] reg_ok(c, c.regs@[k])
}

/// A cell may go to another: up, or a pointer to where more pointers go.
pub open spec fn cto1(a: Cell, b: Cell) -> bool {
    isn(a) && !(b is K) || b is S || a == b || (a matches Cell::P(d, j) && (b matches Cell::P(e, k) && j == k && ple(d, e)))
}

/// A pointer to anywhere in its region: a word of such cells may be made of parts, for if it is still a pointer then all its bytes are
/// of one object, which lies there.
pub open spec fn anyp(c: Cert, a: Cell) -> bool { a matches Cell::P(d, _) && d.lo == 0 && d.st == 1 && d.hi > 0 && d.hi == top(reg_of(c, d.reg as nat)) }

/// **Bytes of cells `v` may be laid over cells `k`** as they are: like `cto`, or where words may be made of parts.
pub open spec fn ctow(c: Cert, v: Cs, k: Cs) -> bool {
    v.len() == k.len() && forall|i: int| 0 <= i < v.len() ==> cto1(#[trigger] v[i], k[i]) && (isn(v[i]) || k[i] is S || anyp(c, k[i]) || whole(k, i) && whole(v, i))
}

/// **A value of cells `v` may be stored over cells `k`**: every byte may go there, and a word that is only partly overwritten gets numbers only.
pub open spec fn cto(v: Cs, k: Cs) -> bool { v.len() == k.len() && forall|i: int| 0 <= i < v.len() ==> cto1(#[trigger] v[i], k[i]) && (isn(v[i]) || whole(k, i)) }

// ------------------------------------------------------------------ typed copies

/// An integer, copied.
pub open spec fn tint(l: Cs) -> Cs { if allk(l) { l } else { fill(if nos(l) { Cell::N } else { Cell::S }, l.len()) } }

/// A word of a pointer type, copied.
pub open spec fn tword(l: Cs) -> Cs {
    if alnn(l) { fill(Cell::N, l.len()) } else if pubw(l) { fill(Cell::W, l.len()) } else if l[0] is P && l == pw(l[0]->P_0) { l } else { fill(Cell::S, l.len()) }
}

pub open spec fn cjoins(a: Cs, b: Cs) -> Cs { Seq::new(a.len(), |i: int| cjoin(a[i], b[i])) }

/// `v` joined to `a` from `o`.
pub open spec fn cput(a: Cs, o: nat, v: Cs) -> Cs { cjoins(a, cover(fill(Cell::N, a.len()), o, v)) }

pub open spec fn mended(r: Option<Cs>) -> Option<Cs> { match r { Some(l) => Some(mend(l)), None => None } }

/// **The cells of a typed copy** of a `t` with cells `l`; `None` if the tag of an enum may be secret. An enum has what any of its variants has.
pub open spec fn tc(m: MirCrate, t: Ty, l: Cs, fuel: nat) -> Option<Cs>
    decreases fuel, 0nat, 0nat,
{
    if fuel == 0 { Some(fill(Cell::S, l.len())) } else {
        let f = (fuel - 1) as nat;
        let any = Some(fill(Cell::S, l.len()));
        match (szal(m, t), rigid(m, t)) {
            (Some((n, _)), Some(r)) => if n != l.len() { any } else if prim(m, t) is Some { Some(tint(l)) } else {
                match r {
                    RigidTy::Ref(_, _, _) | RigidTy::RawPtr(_, _) | RigidTy::FnPtr(_) =>
                        if n == 8 { Some(tword(l)) } else if n == 16 { Some(tword(csub(l, 0, 8)) + tword(csub(l, 8, 8))) } else { any },
                    RigidTy::Pat(base, _) => tc(m, base, l, f),
                    RigidTy::Array(_, _) => match (elem(m, t), arr_len(m, t)) { (Some((e, z)), Some(c)) => mended(tc_elems(m, e, z, l, f, c)), _ => any },
                    RigidTy::Tuple(_) | RigidTy::Closure(_, _) => match (fld_tys(m, t, 0), offs_of(layout(m, t)->Some_0.fields)) {
                        (Some(ts), Some(os)) => if ts.len() == os.len() { mended(tc_flds(m, ts, os, l, f, ts.len())) } else { any },
                        _ => any,
                    },
                    RigidTy::Adt(_, _) => match adt_row(m, t) {
                        Some(row) => if row.kind is Union { Some(mend(l)) } else if !tag_nos(m, t, l) { None } else { mended(tc_vars(m, t, l, f, row.variants@.len())) },
                        None => any,
                    },
                    _ => any,
                }
            },
            _ => any,
        }
    }
}

pub open spec fn tag_nos(m: MirCrate, t: Ty, l: Cs) -> bool {
    layout(m, t) matches Some(y) ==> (tag_at(y) matches Some((off, n, _)) ==> (off + n <= l.len() ==> nos(csub(l, off, n))))
}

/// The first `n` variants, joined.
pub open spec fn tc_vars(m: MirCrate, t: Ty, l: Cs, fuel: nat, n: nat) -> Option<Cs>
    decreases fuel, 2nat, n,
{
    if n == 0 { Some(fill(Cell::N, l.len())) } else {
        let v = (n - 1) as nat;
        match (tc_vars(m, t, l, fuel, v), fld_tys(m, t, v), var_offs(layout(m, t)->Some_0, v)) {
            (Some(a), Some(ts), Some(os)) => if ts.len() != os.len() { Some(a) } else { match tc_flds(m, ts, os, l, fuel, ts.len()) { Some(b) => Some(cjoins(a, b)), None => None } },
            (a, _, _) => a,
        }
    }
}

/// The first `n` fields, on uninitialised bytes.
pub open spec fn tc_flds(m: MirCrate, ts: Seq<Ty>, os: Seq<MachineSize>, l: Cs, fuel: nat, n: nat) -> Option<Cs>
    decreases fuel, 1nat, n,
{
    if n == 0 || n > ts.len() { Some(fill(Cell::N, l.len())) } else {
        let i = (n - 1) as nat;
        match (tc_flds(m, ts, os, l, fuel, i), off_at(os, i), szal(m, ts[i as int])) {
            (Some(a), Some(o), Some((z, _))) => if o + z > l.len() { Some(a) } else {
                match tc(m, ts[i as int], csub(l, o, z), fuel) { Some(v) => Some(cput(a, o, v)), None => None }
            },
            (a, _, _) => a,
        }
    }
}

/// The first `n` elements at stride `z`.
pub open spec fn tc_elems(m: MirCrate, e: Ty, z: nat, l: Cs, fuel: nat, n: nat) -> Option<Cs>
    decreases fuel, 1nat, n,
{
    if n == 0 { Some(fill(Cell::N, l.len())) } else {
        let i = (n - 1) as nat;
        match tc_elems(m, e, z, l, fuel, i) {
            Some(a) => if n * z > l.len() { Some(a) } else { match tc(m, e, csub(l, i * z, z), fuel) { Some(v) => Some(cput(a, i * z, v)), None => None } },
            None => None,
        }
    }
}

// ------------------------------------------------------------------ reads and writes

pub open spec fn reg_of(c: Cert, k: nat) -> Reg { c.regs@[k as int] }

/// **The cells of a `t` read through `d`**: the same wherever `d` lets it be.
pub open spec fn rd(c: Cert, m: MirCrate, d: Pd, t: Ty) -> Option<Cs> {
    match szal(m, t) {
        Some((n, _)) => {
            let r = reg_of(c, d.reg as nat);
            let v = tc(m, t, cut(r, d.lo as int, n), tfuel(m));
            if forall|s: int| #[trigger] pin(d, s) && roomy(r, s, n) ==> tc(m, t, cut(r, s, n), tfuel(m)) == v { v } else { None }
        },
        None => None,
    }
}

/// **`v` may be written through `d`**, wherever `d` lets it be.
pub open spec fn wr(c: Cert, d: Pd, v: Cs) -> bool {
    let r = reg_of(c, d.reg as nat);
    forall|s: int| #[trigger] pin(d, s) && roomy(r, s, v.len()) ==> cto(v, cut(r, s, v.len()))
}

// ------------------------------------------------------------------ what labels mean

/// The region of each object of a run.
pub type Rm = Seq<nat>;

/// What a word holds.
pub spec const AW: nat = 0x1_0000_0000_0000_0000;

/// `p` goes where `d` says, as long as it is in its object, and is an address that a word holds.
pub open spec fn ptok(c: Cert, rm: Rm, mem: Mem, d: Pd, p: PV) -> bool {
    p.prov matches Some(Prov::Obj { id, .. }) ==> {
        let o = mem.objs[id as int];
        &&& id < rm.len() && rm[id as int] == d.reg && p.addr < AW
        &&& o.addr <= p.addr <= o.addr + o.size ==> pin(d, pos(reg_of(c, d.reg as nat), p.addr - o.addr))
    }
}

/// A byte's provenance.
pub open spec fn bok(rm: Rm, c: Cell, b: AB) -> bool {
    b matches AB::By(_, p) ==> match c {
        Cell::N => p is None,
        Cell::K(v) => p is None && b->By_0 == v,
        Cell::W => p matches Some(Prov::Obj { id, .. }) ==> id < rm.len() && rm[id as int] == 0,
        Cell::P(d, _) => p matches Some(Prov::Obj { id, .. }) ==> id < rm.len() && rm[id as int] == d.reg,
        Cell::S => true,
    }
}

/// The word from `w`, if it is a pointer.
pub open spec fn wok(c: Cert, rm: Rm, mem: Mem, l: Cs, bs: Seq<AB>, w: int) -> bool {
    0 <= w < l.len() ==> (l[w] matches Cell::P(d, _) ==> (full(l, w, d) ==> (dec_pv(bs.subrange(w, w + 8)) matches Some(p) ==> ptok(c, rm, mem, d, p))))
}

/// Bytes with cells of which some may be cut words.
pub open spec fn raw(c: Cert, rm: Rm, mem: Mem, l: Cs, bs: Seq<AB>) -> bool {
    bs.len() == l.len() && (forall|i: int| 0 <= i < l.len() ==> bok(rm, #[trigger] l[i], bs[i])) && forall|w: int| #[trigger] wok(c, rm, mem, l, bs, w)
}

/// **Bytes `bs` have cells `l`.**
pub open spec fn vok(c: Cert, rm: Rm, mem: Mem, l: Cs, bs: Seq<AB>) -> bool { wf(l) && raw(c, rm, mem, l, bs) }

/// Object `o` is in region `r`, below the end of the address space.
pub open spec fn ook(c: Cert, rm: Rm, mem: Mem, r: Reg, o: Obj) -> bool { o.addr + o.size < AW && (!r.rep ==> o.size == r.cells@.len()) && raw(c, rm, mem, cut(r, 0, o.size), o.bytes) }

/// **Memory is as the certificate says**, when object `k` is in region `rm[k]`.
pub open spec fn mok(c: Cert, rm: Rm, mem: Mem) -> bool {
    rm.len() == mem.objs.len() && forall|k: int| 0 <= k < rm.len() ==> (#[trigger] rm[k]) < c.regs@.len() && ook(c, rm, mem, reg_of(c, rm[k]), mem.objs[k])
}

/// The classes of memory, for the half on two runs.
pub open spec fn labs(c: Cert, rm: Rm, mem: Mem) -> Seq<Seq<Cb>> { Seq::new(rm.len(), |k: int| clss(cut(reg_of(c, rm[k]), 0, mem.objs[k].size))) }

} // verus!
