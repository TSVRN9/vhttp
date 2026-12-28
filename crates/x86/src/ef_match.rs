//! **What the variables and the private objects of a cut are at a node**: proposals for the checks of `ef_arrive` and `ef_enter`.
//!
//! Nothing here is trusted and nothing is claimed but that the terms are in the arena: the checks decide whether the proposal is right. A cut's term is laid beside the
//! node's: a variable takes the node's term, a sum with a constant the node's term less that constant, and two terms of one operator are taken apart.
use crate::ef_act::{Rd, Site};
use crate::ef_call::{Ent, Place};
use crate::ef_cut::Stop;
use crate::ef_seg::OUT;
use crate::ef_state::*;
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::tv_cut::ids_in;
#[cfg(verus_keep_ghost)]
use crate::tv_mt::lemma_ext_refl;
use crate::tv_sym::*;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// The proposal so far. `base`: the number of the first variable asked for. `got`: 3 for a variable that is found where it stands alone or with a constant, 2 for one found within another operation, whose
/// parts may be others by now, 1 for one of which only low bytes were asked for: what is found better later counts. `part`: which of these this place is. `gop`: which objects are found.
pub struct Mt { pub base: usize, pub ids: Vec<usize>, pub got: Vec<u8>, pub part: u8, pub ps: Vec<usize>, pub gop: Vec<bool> }

pub open spec fn mt_ok(ns: Seq<Node>, t: Mt) -> bool { t.got@.len() == t.ids@.len() && t.gop@.len() == t.ps@.len() && ids_in(ns, t.ids@) }

/// The arena has grown and the proposal is in it.
pub open spec fn went_on(a0: Arena, a1: Arena, t: Mt) -> bool { a1.wf() && ext(a0, a1) && mt_ok(a1.ns@, t) }

/// `nv` variables from `base` on and `np` objects, none found.
fn none_yet(a: &mut Arena, base: usize, nv: usize, np: usize) -> (r: Mt)
    requires old(a).wf(),
    ensures went_on(*old(a), *final(a), r),
{
    let z = konst(a, 0);
    let mut t = Mt { base, ids: Vec::new(), got: Vec::new(), part: 3, ps: Vec::new(), gop: Vec::new() };
    let mut i: usize = 0;
    while i < nv
        invariant mt_ok(a.ns@, t), z < a.ns@.len(),
        decreases nv - i,
    {
        t.ids.push(z);
        t.got.push(0);
        i += 1;
    }
    i = 0;
    while i < np
        invariant mt_ok(a.ns@, t),
        decreases np - i,
    {
        t.ps.push(0);
        t.gop.push(false);
        i += 1;
    }
    t
}

proof fn lemma_mt_ext(a: Arena, b: Arena, t: Mt)
    requires ext(a, b), mt_ok(a.ns@, t),
    ensures mt_ok(b.ns@, t),
{
}

/// The node's `x` can be the cut's `i` by its first operation: `b + n * 72` beside `(b + m * 72) + 72` would name `b` wrongly, which the memory may tell (`mems`).
fn shaped(cs: &Arena, i: usize, a: &Arena, x: usize) -> bool
    requires i < cs.ns@.len(), x < a.ns@.len(),
{
    match (cs.ns[i], a.ns[x]) { (Node::Bin(o, _, _), Node::Bin(p, _, _)) => op_eq(o, p), (Node::Bin(_, _, _), _) => false, _ => true }
}

/// The cut's term `i` beside the node's `x`.
fn term(cs: &Arena, i: usize, a: &mut Arena, x: usize, t: &mut Mt, fuel: u8)
    requires old(a).wf(), x < old(a).ns@.len(), mt_ok(old(a).ns@, *old(t)),
    ensures went_on(*old(a), *final(a), *final(t)),
    decreases fuel,
{
    let ghost a0 = *a;
    proof { lemma_ext_refl(*a); }
    if fuel == 0 || i >= cs.ns.len() { return; }
    match cs.ns[i] {
        Node::Var(v) => {
            if v >= t.base && v - t.base < t.ids.len() && t.got[v - t.base] < t.part {
                let k = v - t.base;
                t.ids.set(k, x);
                t.got.set(k, t.part);
            }
        },
        Node::Bin(o, p, q) => {
            if p >= cs.ns.len() || q >= cs.ns.len() { return; }
            if let (Op::Add, Node::Const(c)) = (o, cs.ns[q]) {
                let y = bin_c(a, Op::Sub, x, c, 8);
                proof { lemma_mt_ext(a0, *a, *t); }
                let ghost a1 = *a;
                term(cs, p, a, y, t, fuel - 1);
                proof { lemma_ext_trans(a0, a1, *a); }
                return;
            }
            if let Node::Bin(o2, y, z) = a.ns[x] {
                if op_eq(o, o2) && y < a.ns.len() && z < a.ns.len() && shaped(cs, p, a, y) && shaped(cs, q, a, z) {
                    let was = t.part;
                    if t.part > 2 { t.part = 2; }
                    term(cs, p, a, y, t, fuel - 1);
                    let ghost a1 = *a;
                    term(cs, q, a, z, t, fuel - 1);
                    t.part = was;
                    proof { lemma_ext_trans(a0, a1, *a); }
                }
            }
        },
        Node::Low(n, p) => {
            if let Node::Low(n2, y) = a.ns[x] { if n == n2 && y < a.ns.len() { term(cs, p, a, y, t, fuel - 1); return; } }
            let was = t.part;
            t.part = 1;
            term(cs, p, a, x, t, fuel - 1);
            t.part = was;
        },
        _ => {},
    }
}

/// The cut's object `i` is the node's `j`.
fn obj(i: usize, j: usize, t: &mut Mt, Ghost(ns): Ghost<Seq<Node>>)
    requires mt_ok(ns, *old(t)),
    ensures mt_ok(ns, *final(t)),
{
    if i < t.ps.len() && !t.gop[i] {
        t.ps.set(i, j);
        t.gop.set(i, true);
    }
}

fn ptr(cs: &Arena, c: PK, a: &mut Arena, k: PK, t: &mut Mt)
    requires old(a).wf(), mt_ok(old(a).ns@, *old(t)),
    ensures went_on(*old(a), *final(a), *final(t)),
{
    proof { lemma_ext_refl(*a); }
    match (c, k) {
        (PK::Word(x), PK::Word(y)) => if y < a.ns.len() { term(cs, x, a, y, t, 16) },
        (PK::Own { ob: i, off: x }, PK::Own { ob: j, off: y }) => {
            obj(i, j, t, Ghost(a.ns@));
            if y < a.ns.len() { term(cs, x, a, y, t, 16) }
        },
        _ => {},
    }
}

fn place(cs: &Arena, c: &SPl, a: &mut Arena, k: &SPl, t: &mut Mt)
    requires old(a).wf(), mt_ok(old(a).ns@, *old(t)),
    ensures went_on(*old(a), *final(a), *final(t)),
{
    let ghost a0 = *a;
    ptr(cs, c.p, a, k.p, t);
    let ghost a1 = *a;
    if let (Some(x), Some(y)) = (c.meta, k.meta) {
        ptr(cs, x, a, y, t);
        proof { lemma_ext_trans(a0, a1, *a); }
    }
}

/// The activations `c` beside those of `k` from `lo` on.
fn acts(cs: &Arena, c: &Vec<SFr>, a: &mut Arena, k: &Vec<SFr>, lo: usize, t: &mut Mt)
    requires old(a).wf(), mt_ok(old(a).ns@, *old(t)),
    ensures went_on(*old(a), *final(a), *final(t)),
{
    let ghost a0 = *a;
    proof { lemma_ext_refl(*a); }
    if lo >= k.len() { return; }
    let mut i: usize = 0;
    while i < c.len() && i < k.len() - lo
        invariant went_on(a0, *a, *t), lo <= k@.len(),
        decreases c.len() - i,
    {
        let (x, y) = (&c[i], &k[lo + i]);
        let mut j: usize = 0;
        while j < x.locs.len() && j < y.locs.len()
            invariant went_on(a0, *a, *t),
            decreases x.locs.len() - j,
        {
            let ghost a1 = *a;
            match (x.locs[j], y.locs[j]) {
                (LK::Pub(u, _, _), LK::Pub(v, _, _)) => if v < a.ns.len() { term(cs, u, a, v, t, 16); proof { lemma_ext_trans(a0, a1, *a); } },
                (LK::Priv(u), LK::Priv(v)) => obj(u, v, t, Ghost(a.ns@)),
                _ => {},
            }
            j += 1;
        }
        let ghost a1 = *a;
        if let (Some(d), Some(e)) = (&x.dest, &y.dest) { place(cs, d, a, e, t); proof { lemma_ext_trans(a0, a1, *a); } }
        i += 1;
    }
}

fn chunks(cs: &Arena, c: &Vec<Ck>, a: &mut Arena, k: &Vec<Ck>, t: &mut Mt)
    requires old(a).wf(), mt_ok(old(a).ns@, *old(t)),
    ensures went_on(*old(a), *final(a), *final(t)),
{
    let ghost a0 = *a;
    proof { lemma_ext_refl(*a); }
    let mut j: usize = 0;
    while j < c.len() && j < k.len()
        invariant went_on(a0, *a, *t),
        decreases c.len() - j,
    {
        let ghost a1 = *a;
        match (c[j].k, k[j].k) {
            // of a term that is wider than the bytes, those bytes, unless the variable is found elsewhere
            (CK::Int(u), CK::Int(v)) if (c[j].n == 1 || c[j].n == 2 || c[j].n == 4) && v < a.ns.len() && is_var(cs, u) && matches!(a.ns[v], Node::Bin(..)) => {
                let was = t.part;
                t.part = 1;
                let l = low(a, c[j].n as u8, v);
                proof { lemma_mt_ext(a1, *a, *t); }
                let ghost a2 = *a;
                term(cs, u, a, l, t, 16);
                t.part = was;
                proof { lemma_ext_trans(a1, a2, *a); lemma_ext_trans(a0, a1, *a); }
            },
            (CK::Int(u), CK::Int(v)) | (CK::Word(u), CK::Word(v)) | (CK::Word(u), CK::Int(v)) | (CK::Nil(u), CK::Nil(v)) => if v < a.ns.len() { term(cs, u, a, v, t, 16); proof { lemma_ext_trans(a0, a1, *a); } },
            (CK::Own { ob: i, off: u }, CK::Own { ob: h, off: v }) => {
                obj(i, h, t, Ghost(a.ns@));
                if v < a.ns.len() { term(cs, u, a, v, t, 16); proof { lemma_ext_trans(a0, a1, *a); } }
            },
            _ => {},
        }
        j += 1;
    }
}

/// The private objects found, and those that their bytes lead to, `turns` deep.
fn objs(cs: &Arena, c: &Vec<Ob>, a: &mut Arena, k: &Vec<Ob>, t: &mut Mt, turns: usize)
    requires old(a).wf(), mt_ok(old(a).ns@, *old(t)),
    ensures went_on(*old(a), *final(a), *final(t)),
{
    let ghost a0 = *a;
    proof { lemma_ext_refl(*a); }
    let mut n: usize = 0;
    while n < turns
        invariant went_on(a0, *a, *t),
        decreases turns - n,
    {
        let mut i: usize = 0;
        while i < c.len()
            invariant went_on(a0, *a, *t),
            decreases c.len() - i,
        {
            if i < t.ps.len() && t.gop[i] && t.ps[i] < k.len() {
                let ghost a1 = *a;
                let j = t.ps[i];
                chunks(cs, &c[i].cs, a, &k[j].cs, t);
                proof { lemma_ext_trans(a0, a1, *a); }
            }
            i += 1;
        }
        n += 1;
    }
}

fn is_var(a: &Arena, t: usize) -> bool { t < a.ns.len() && matches!(a.ns[t], Node::Var(_)) }

/// The registers, all or those that a callee preserves, and the slots. `plain`: only what is a variable as it stands.
fn mach_by(cs: &Arena, c: &MS, a: &mut Arena, m: &MS, all: bool, plain: bool, t: &mut Mt)
    requires old(a).wf(), mt_ok(old(a).ns@, *old(t)),
    ensures went_on(*old(a), *final(a), *final(t)),
{
    let ghost a0 = *a;
    proof { lemma_ext_refl(*a); }
    let mut r: usize = 0;
    while r < 16 && r < c.g.len() && r < m.g.len()
        invariant went_on(a0, *a, *t),
        decreases 16 - r,
    {
        if (all || r == 3 || r == 5 || r >= 12) && m.g[r] < a.ns.len() && (!plain || is_var(cs, c.g[r])) {
            let ghost a1 = *a;
            term(cs, c.g[r], a, m.g[r], t, 16);
            proof { lemma_ext_trans(a0, a1, *a); }
        }
        r += 1;
    }
    let mut i: usize = 0;
    while i < c.stk.len()
        invariant went_on(a0, *a, *t),
        decreases c.stk.len() - i,
    {
        let mut j: usize = 0;
        while j < m.stk.len()
            invariant went_on(a0, *a, *t), i < c.stk@.len(),
            decreases m.stk.len() - j,
        {
            if c.stk[i].off == m.stk[j].off && c.stk[i].n == m.stk[j].n && m.stk[j].t < a.ns.len() && (!plain || is_var(cs, c.stk[i].t)) {
                let ghost a1 = *a;
                term(cs, c.stk[i].t, a, m.stk[j].t, t, 16);
                proof { lemma_ext_trans(a0, a1, *a); }
            }
            j += 1;
        }
        i += 1;
    }
}

/// What has a name of its own first: where a sum is met before, the variable would be solved for, and be a term that only the facts know to be the same.
fn mach(cs: &Arena, c: &MS, a: &mut Arena, m: &MS, all: bool, t: &mut Mt)
    requires old(a).wf(), mt_ok(old(a).ns@, *old(t)),
    ensures went_on(*old(a), *final(a), *final(t)),
{
    let ghost a0 = *a;
    mach_by(cs, c, a, m, all, true, t);
    let ghost a1 = *a;
    mach_by(cs, c, a, m, all, false, t);
    proof { lemma_ext_trans(a0, a1, *a); }
}

/// The slots `ks`, which the machine has in its log: `down` below what variable `v` is, or up from it. Beside each is the last write of its bytes.
fn logged(cs: &Arena, ks: &Vec<Slot>, v: usize, down: bool, a: &mut Arena, m: &MS, t: &mut Mt)
    requires old(a).wf(), mt_ok(old(a).ns@, *old(t)),
    ensures went_on(*old(a), *final(a), *final(t)),
{
    let ghost a0 = *a;
    proof { lemma_ext_refl(*a); }
    let mut i: usize = 0;
    while i < ks.len()
        invariant went_on(a0, *a, *t),
        decreases ks.len() - i,
    {
        let o = if down { 0u64.wrapping_sub(ks[i].off) } else { ks[i].off };
        let mut j: usize = m.log.len();
        while j > 0
            invariant went_on(a0, *a, *t), i < ks@.len(), j <= m.log@.len(),
            decreases j,
        {
            j -= 1;
            let w = &m.log[j];
            if w.n == ks[i].n && w.t < a.ns.len() && past(a, w.at, v) == Some(o) {
                let ghost a1 = *a;
                term(cs, ks[i].t, a, w.t, t, 16);
                proof { lemma_ext_trans(a0, a1, *a); }
                j = 0;
            }
        }
        i += 1;
    }
}

/// Every variable that the cut's term `i` is made of is found, and as well as `by` says (`Mt::got`).
fn found(cs: &Arena, i: usize, t: &Mt, by: u8, fuel: u8) -> (r: bool)
    requires t.got@.len() == t.ids@.len(),
    decreases fuel,
{
    if fuel == 0 || i >= cs.ns.len() { return false; }
    match cs.ns[i] {
        Node::Var(v) => v < t.base || (v - t.base < t.ids.len() && t.got[v - t.base] >= by),
        Node::Const(_) => true,
        Node::Bin(_, p, q) => found(cs, p, t, by, fuel - 1) && found(cs, q, t, by, fuel - 1),
        Node::Low(_, p) => found(cs, p, t, by, fuel - 1),
        _ => false,
    }
}

/// What the facts say is the value of the load `l`, else the load itself.
fn known_as(a: &Arena, fs: &Vec<Fact>, l: usize) -> (r: usize)
    requires a.wf(), l < a.ns@.len(),
    ensures r < a.ns@.len(),
{
    let mut k: usize = 0;
    while k < fs.len()
        decreases fs.len() - k,
    {
        let f = fs[k];
        k += 1;
        if f.v != 0 || f.t >= a.ns.len() { continue; }
        let d = match a.ns[f.t] { Node::Bin(Op::Mul, v, d) => if v < a.ns.len() && d < a.ns.len() && matches!(a.ns[v], Node::Live(_, _)) { d } else { f.t }, _ => f.t };
        if let Node::Bin(Op::Xor, p, x) = a.ns[d] { if p == l && x < a.ns.len() { return x; } }
    }
    l
}

/// The address in the words of the facts: what they say was read there is said of those.
fn named(a: &mut Arena, fs: &Vec<Fact>, p: usize) -> (r: usize)
    requires old(a).wf(), old(a).has(p),
    ensures grew(*old(a), *final(a), r),
{
    proof { lemma_ext_refl(*a); }
    let mut k: usize = 0;
    while k < fs.len()
        invariant a == old(a), a.wf(), a.has(p), k <= fs@.len(), forall|j: int| 0 <= j < k ==> (#[trigger] fs@[j]).t < a.ns@.len(),
        decreases fs.len() - k,
    {
        if fs[k].t >= a.ns.len() { return p; }
        if let Node::Can(_, t, _) = a.ns[fs[k].t] { if t == p { return p; } }
        k += 1;
    }
    match crate::ef_cans::over_can(a, fs, p) { Some(r) => r, None => p }
}

/// What is in memory at the places of which the cut says what is there: the last write to one, else what the node found there.
fn mems(cs: &Arena, es: &Vec<Rd>, a: &mut Arena, fs: &Vec<Fact>, m: &MS, t: &mut Mt)
    requires old(a).wf(), mt_ok(old(a).ns@, *old(t)),
    ensures went_on(*old(a), *final(a), *final(t)),
{
    let ghost a0 = *a;
    proof { lemma_ext_refl(*a); }
    let mut i: usize = 0;
    while i < es.len()
        invariant went_on(a0, *a, *t),
        decreases es.len() - i,
    {
        let e = &es[i];
        i += 1;
        let o = match e.w { Some(o) => o, None => continue };
        // what was found within a sum only is found better here: `h + i` beside `(i + h) + 1` names `h` wrongly
        if found(cs, o.t, t, 3, 16) || !found(cs, e.t, t, 1, 16) { continue; }
        let ghost a1 = *a;
        let mut ids: Vec<usize> = Vec::new();
        while ids.len() < t.base
            invariant a.wf(), ext(a1, *a), ids_in(a.ns@, ids@),
            decreases t.base - ids.len(),
        {
            let ghost a2 = *a;
            let v = intern(a, Node::Var(ids.len()));
            proof { lemma_ext_trans(a1, a2, *a); }
            ids.push(v);
        }
        let mut k: usize = 0;
        while k < t.ids.len()
            invariant a.wf(), ext(a1, *a), ids_in(a.ns@, ids@), mt_ok(a1.ns@, *t),
            decreases t.ids.len() - k,
        {
            ids.push(t.ids[k]);
            k += 1;
        }
        let ghost a2 = *a;
        let p = match crate::ef_join::build(cs, e.t, &ids, a, 40) { Some(p) => p, None => { proof { lemma_ext_trans(a1, a2, *a); lemma_ext_trans(a0, a1, *a); lemma_mt_ext(a1, *a, *t); } continue; } };
        let ghost ab = *a;
        let p = named(a, fs, p);
        let ghost a3 = *a;
        proof { lemma_ext_trans(a1, a2, ab); lemma_ext_trans(a1, ab, a3); }
        let mut x: Option<usize> = None;
        let mut j = m.log.len();
        while j > 0 && x.is_none()
            invariant j <= m.log@.len(), a.wf(), x matches Some(v) ==> v < a.ns@.len(),
            decreases j,
        {
            j -= 1;
            if m.log[j].at == p && m.log[j].n == o.n && m.log[j].t < a.ns.len() { x = Some(m.log[j].t); }
        }
        let y = match x { Some(y) => y, None => { if !(o.n == 1 || o.n == 2 || o.n == 4 || o.n == 8) { proof { lemma_ext_trans(a0, a1, *a); lemma_mt_ext(a1, *a, *t); } continue; } let l = intern(a, Node::Load(o.n, p)); known_as(a, fs, l) } };
        let ghost a4 = *a;
        proof { lemma_ext_refl(a3); lemma_ext_trans(a1, a3, a4); lemma_mt_ext(a1, a4, *t); }
        term(cs, o.t, a, y, t, 16);
        proof { lemma_ext_trans(a1, a4, *a); lemma_ext_trans(a0, a1, *a); }
    }
}

/// A variable that is a load gets the name that the facts have for what was read: what may be read through it is said of that name.
fn called(a: &Arena, fs: &Vec<Fact>, t: &mut Mt)
    requires a.wf(), mt_ok(a.ns@, *old(t)),
    ensures mt_ok(a.ns@, *final(t)),
{
    let mut k: usize = 0;
    while k < t.ids.len()
        invariant a.wf(), mt_ok(a.ns@, *t),
        decreases t.ids.len() - k,
    {
        let x = t.ids[k];
        proof { assert(t.ids@[k as int] < a.ns@.len()); }
        if let Node::Load(_, _) = a.ns[x] { let y = known_as(a, fs, x); t.ids.set(k, y); }
        k += 1;
    }
}

/// `t` is a sum with a selection `n ^ (n & -b)` in it, as far as `d` terms down.
fn selects(a: &Arena, t: usize, d: u8) -> bool
    decreases d,
{
    if d == 0 || t >= a.ns.len() { return false; }
    match a.ns[t] {
        Node::Bin(Op::Xor, _, y) => y < a.ns.len() && matches!(a.ns[y], Node::Bin(Op::And, _, _)),
        Node::Bin(Op::Add | Op::Sub | Op::Mul, x, y) => selects(a, x, d - 1) || selects(a, y, d - 1),
        _ => false,
    }
}

/// A variable that is a place chosen by a condition gets it as the facts have it chosen: what they say of that place they say of the one that MIR has, which has gone one of the ways.
fn chosen(a: &mut Arena, fs: &Vec<Fact>, t: &mut Mt)
    requires old(a).wf(), mt_ok(old(a).ns@, *old(t)), facts_in(old(a).ns@, fs@),
    ensures went_on(*old(a), *final(a), *final(t)),
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); }
    let mut k: usize = 0;
    while k < t.ids.len()
        invariant a.wf(), ext(a0, *a), mt_ok(a.ns@, *t), facts_in(a.ns@, fs@),
        decreases t.ids.len() - k,
    {
        let x = t.ids[k];
        proof { assert(t.ids@[k as int] < a.ns@.len()); }
        if selects(a, x, 6) {
            let ghost a1 = *a;
            let y = crate::tv_mx::simp(a, fs, x, 16);
            let ghost a2 = *a;
            let y = crate::tv_named::named(a, fs, y);
            proof { lemma_ext_trans(a1, a2, *a); lemma_ext_trans(a0, a1, *a); lemma_mt_ext(a1, *a, *t); }
            t.ids.set(k, y);
        }
        k += 1;
    }
}

/// The variables and private objects of the cut `c` at the node. The variables below `V_CUT` are the entry's, which the check knows.
pub fn at_cut(c: &Stop, a: &mut Arena, fs: &Vec<Fact>, m: &MS, st: &SSt) -> (r: (Vec<usize>, Vec<usize>))
    requires old(a).wf(), facts_in(old(a).ns@, fs@),
    ensures final(a).wf(), ext(*old(a), *final(a)), ids_in(final(a).ns@, r.0@),
{
    let ghost a0 = *a;
    let mut t = none_yet(a, V_CUT, c.nv, c.st.obs.len());
    let ghost a1 = *a;
    acts(&c.a, &c.st.frs, a, &st.frs, 0, &mut t);
    let ghost a2 = *a;
    mach(&c.a, &c.m, a, m, true, &mut t);
    let ghost a3 = *a;
    objs(&c.a, &c.st.obs, a, &st.obs, &mut t, 4);
    let ghost a4 = *a;
    proof { lemma_ext_trans(a0, a1, a2); lemma_ext_trans(a0, a2, a3); lemma_ext_trans(a0, a3, a4); }
    called(a, fs, &mut t);
    mems(&c.a, &c.cans, a, fs, m, &mut t);
    proof { lemma_ext_trans(a0, a4, *a); }
    called(a, fs, &mut t);
    let ghost a5 = *a;
    chosen(a, fs, &mut t);
    proof { lemma_ext_trans(a0, a5, *a); }
    (t.ids, t.ps)
}

/// `k` if the term `x` is the entry's variable `v` and `k` more.
pub fn past(a: &Arena, x: usize, v: usize) -> (r: Option<u64>) {
    if x >= a.ns.len() { return None; }
    match a.ns[x] {
        Node::Var(u) => if u == v { Some(0) } else { None },
        Node::Bin(o, y, z) => {
            if y >= a.ns.len() || z >= a.ns.len() { return None; }
            match (o, a.ns[y], a.ns[z]) {
                (Op::Add, Node::Var(u), Node::Const(k)) => if u == v { Some(k) } else { None },
                (Op::Sub, Node::Var(u), Node::Const(k)) => if u == v { Some(0u64.wrapping_sub(k)) } else { None },
                _ => None,
            }
        },
        _ => None,
    }
}

/// Where the return address is, below that of the entry, and what it is, from the image's base on: the machine is at the first instruction of a callee. After a tail jump it is the entry's own.
pub fn called_from(a: &Arena, m: &MS) -> (r: Option<(u64, u64)>) {
    if m.g.len() != 16 { return None; }
    let d = 0u64.wrapping_sub(past(a, m.g[4], V_RSP)?);
    if d == 0 { return Some((0, OUT)); }
    let mut j: usize = 0;
    while j < m.stk.len()
        decreases m.stk.len() - j,
    {
        if m.stk[j].off == d && m.stk[j].n == 8 { return match past(a, m.stk[j].t, V_BASE) { Some(p) => Some((d, p)), None => None }; }
        j += 1;
    }
    None
}

/// The words that the caller may have put there as arguments, one above the return address `d` after the other.
fn args_at(m: &MS, d: u64, n: usize) -> (r: Vec<usize>) {
    let mut r: Vec<usize> = Vec::new();
    while r.len() < n && r.len() < 0xffff
        decreases n - r.len(),
    {
        let e = 8 + 8 * r.len() as u64;
        if d < e { return r; }
        let mut j: usize = 0;
        while j < m.stk.len() && !(m.stk[j].off == d - e && m.stk[j].n == 8)
            invariant d >= e, j <= m.stk@.len(),
            decreases m.stk.len() - j,
        { j += 1; }
        if j == m.stk.len() { return r; }
        r.push(m.stk[j].t);
    }
    r
}

/// The proposal for the call at the site `s`, number `k`, of the callee whose entry is the cut `c`; `d` as `called_from` gives it, `lent`: the callee writes its result to an area; `n2`: so many arguments it gets on the stack.
pub fn at_call(s: &Site, k: usize, c: &Stop, d: u64, lent: bool, n2: usize, a: &mut Arena, fs: &Vec<Fact>, m: &MS, st: &SSt) -> (r: Option<Ent>)
    requires old(a).wf(),
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some(x) ==> x.t == k && ids_in(final(a).ns@, x.ids@) && ids_in(final(a).ns@, x.ids2@),
{
    let ghost a0 = *a;
    proof { lemma_ext_refl(*a); }
    if m.g.len() != 16 { return None; }
    let ar = if !lent { Place::Frame(0) } else {
        match (past(a, m.g[7], V_RSP), past(a, m.g[7], V_GPR + 7)) { (Some(o), _) => Place::Frame(0u64.wrapping_sub(o)), (_, Some(e)) => Place::Lent(e), _ => return None }
    };
    let n = s.st.frs.len();
    // the caller
    let mut t = none_yet(a, V_CUT, s.nv, s.st.obs.len());
    let ghost a1 = *a;
    acts(&s.a, &s.st.frs, a, &st.frs, 0, &mut t);
    let ghost a2 = *a;
    mach(&s.a, &s.m, a, m, false, &mut t);
    let ghost b3 = *a;
    logged(&s.a, &s.bare, V_RSP, true, a, m, &mut t);
    let ghost c3 = *a;
    logged(&s.a, &s.kept, V_GPR + 7, false, a, m, &mut t);
    let ghost a3 = *a;
    proof { lemma_ext_trans(a2, b3, c3); lemma_ext_trans(a2, c3, a3); }
    if lent && m.g[7] < a.ns.len() { term(&s.a, s.area, a, m.g[7], &mut t, 16); } else { proof { lemma_ext_refl(*a); } }
    let ghost a4 = *a;
    if n < st.frs.len() { if let (Some(d), Some(e)) = (&s.dest, &st.frs[n].dest) { place(&s.a, d, a, e, &mut t); } else { proof { lemma_ext_refl(*a); } } } else { proof { lemma_ext_refl(*a); } }
    let ghost a5 = *a;
    objs(&s.a, &s.st.obs, a, &st.obs, &mut t, 4);
    let ghost b6 = *a;
    mems(&s.a, &s.cans, a, fs, m, &mut t);
    let ghost a6 = *a;
    proof { lemma_ext_trans(a0, a1, a2); lemma_ext_trans(a0, a2, a3); lemma_ext_trans(a0, a3, a4); lemma_ext_trans(a0, a4, a5); lemma_ext_trans(a0, a5, b6); lemma_ext_trans(a0, b6, a6); }
    // the callee
    let mut u = none_yet(a, V_CUT, c.nv, c.st.obs.len());
    let ghost a7 = *a;
    acts(&c.a, &c.st.frs, a, &st.frs, n, &mut u);
    let ghost a8 = *a;
    mach(&c.a, &c.m, a, m, true, &mut u);
    let ghost a9 = *a;
    objs(&c.a, &c.st.obs, a, &st.obs, &mut u, 4);
    proof {
        lemma_ext_trans(a6, a7, a8);
        lemma_ext_trans(a6, a8, a9);
        lemma_ext_trans(a6, a9, *a);
        lemma_ext_trans(a0, a6, *a);
        lemma_mt_ext(a6, *a, t);
    }
    Some(Ent { args: args_at(m, d, n2), t: k, ids: t.ids, ps: t.ps, ids2: u.ids, ps2: u.ps, d, ar })
}

} // verus!
