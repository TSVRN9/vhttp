//! Where a callee's regions are in its caller's memory (docs/x86/design.md §8): on the caller's own stack, at or above the callee's frame;
//! inside one of the caller's regions; or in read-only data of the image that the caller's check knows. Nothing else is accepted.
use crate::abi::Layout;
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
use crate::tv_mir_agg::as_const;
use crate::tv_mx::rsp_down;
use crate::tv_step_rg::lin;
#[cfg(verus_keep_ghost)]
use crate::tv_step_rg::{lemma_wrap_id, oval};
use crate::tv_step_ro::off_base;
use crate::tv_sym::*;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

/// `c` bytes into the caller's region `h`; `d` bytes below its `rsp` at entry; or read-only.
#[derive(Clone, Copy)]
pub enum Place { In { h: usize, c: u64 }, Own { d: u64 }, Ro }

/// Where a region is and, if the state fixes it, its size.
#[derive(Clone, Copy)]
pub struct Pl { pub x: Place, pub z: Option<u64> }

pub open spec fn span(g: Rg, s: MState) -> int { rg_len(g, s) * g.w }

/// `a` is mapped and not writable.
pub open spec fn ro_at(s0: MState, a: u64) -> bool { s0.mem.dom().contains(a) && !s0.wr.contains(a) }

pub open spec fn within(g: Rg, s: MState, a: u64) -> bool { s.gpr[g.p as int] <= a < s.gpr[g.p as int] + span(g, s) }

/// The callee's region `g`, in the state `s` at a CALL that leaves `rsp` `off` bytes below the caller's at entry, is at `x`. One the callee
/// writes is not over the return address.
pub open spec fn lies(hs: Seq<Rg>, stk: u64, off: u64, g: Rg, x: Place, lay: Layout, s0: MState, s: MState) -> bool {
    let (p, z) = (s.gpr[g.p as int] as int, span(g, s));
    match x {
        Place::In { h, c } => h < hs.len() && crate::tv_mem::para(hs[h as int]) && (g.x ==> hs[h as int].x) && p + z <= 0x1_0000_0000_0000_0000
            && (z > 0 ==> p == s0.gpr[hs[h as int].p as int] + c)
            && forall|a: u64| #[trigger] within(g, s, a) ==> rg_has(hs[h as int], s0, a),
        Place::Own { d } => p == lay.rsp - d && z <= d <= off && off <= stk && (g.x ==> d + 8 <= off),
        Place::Ro => !g.x && p + z <= 0x1_0000_0000_0000_0000 && forall|a: u64| #[trigger] within(g, s, a) ==> ro_at(s0, a),
    }
}

/// `lies` in every state that `m` describes.
pub open spec fn placed(hs: Seq<Rg>, stk: u64, off: u64, ns: Seq<Node>, m: MS, g: Rg, x: Place) -> bool {
    forall|q: Rho, lay: Layout, s0: MState, s: MState| stk <= lay.stk && q.gs == hs && #[trigger] mrel(ns, q, lay, s0, m, s) ==> lies(hs, stk, off, g, x, lay, s0, s)
}

pub open spec fn g_ok(g: Rg) -> bool { g.p < 16 && n_ok(g.w) && crate::tv_mem::para(g) && (g.len matches RLen::Reg(r) ==> r < 16) }

/// The region's size, where the machine state fixes it.
pub open spec fn size_is(ns: Seq<Node>, m: MS, g: Rg, z: u64) -> bool {
    forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] mrel(ns, q, lay, s0, m, s) ==> span(g, s) == z
}

fn size_x(a: &Arena, m: &MS, g: &Rg) -> (r: Option<u64>)
    requires a.wf(), m.g@.len() == 16, forall|i: int| 0 <= i < 16 ==> #[trigger] m.g@[i] < a.ns@.len(), g_ok(*g),
    ensures r matches Some(z) ==> z <= 0xffff_ffff && size_is(a.ns@, *m, *g, z),
{
    let n = match g.len { RLen::Fix(n) => n, RLen::One => 1, RLen::Reg(r) => match as_const(a, m.g[r]) { Some(n) => n, None => return None }, RLen::Rom { .. } | RLen::Arg(_) => return None };
    if n > 0xfff_ffff { return None; }
    proof { assert(0 <= n * g.w <= 0xfff_ffff * 8) by (nonlinear_arith) requires n <= 0xfff_ffff, g.w <= 8; }
    let z = n * g.w as u64;
    proof {
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] mrel(a.ns@, q, lay, s0, *m, s) implies span(*g, s) == z by {
            if let RLen::Reg(r) = g.len { assert(s.gpr[r as int] == val(a.ns@, q, m.g@[r as int])); }
        }
    }
    Some(z)
}

// ---- read-only data ----

/// The bytes from `c` up to `e` in the image are mapped and not writable.
pub open spec fn ro_upto(c: int, e: int, lay: Layout, s0: MState) -> bool {
    lay.base + e <= 0x1_0000_0000_0000_0000 && forall|b: u64| lay.base + c <= b < lay.base + e ==> #[trigger] ro_at(s0, b)
}

fn rom_end(hs: &Vec<Rg>, o: u64) -> (r: Option<u64>)
    requires o <= 0xffff_ffff,
    ensures r matches Some(e) ==> o < e <= 0xffff_ffff && forall|lay: Layout, s0: MState| #[trigger] rgs_ok(hs@, lay, s0) ==> ro_upto(o as int, e as int, lay, s0),
{
    let mut k: usize = 0;
    while k < hs.len()
        invariant k <= hs@.len(), o <= 0xffff_ffff,
        decreases hs@.len() - k,
    {
        let h = hs[k];
        if let RLen::Rom { at, .. } = h.len {
            if at <= o && o - at < h.w as u64 && at + h.w as u64 <= 0xffff_ffff {
                let e = at + h.w as u64;
                proof {
                    assert forall|lay: Layout, s0: MState| #[trigger] rgs_ok(hs@, lay, s0) implies ro_upto(o as int, e as int, lay, s0) by {
                        assert(rg_ok(hs@[k as int], lay, s0));
                        assert(rom_ok(at, h.len->v, h.len->rel, h.w, lay, s0));
                        assert forall|b: u64| lay.base + o <= b < lay.base + e implies #[trigger] ro_at(s0, b) by {
                            let j = b - lay.base - at;
                            lemma_wrap_id(b);
                            assert(wrap(lay.base + at + j) == b);
                            assert(0 <= j < h.w && !s0.wr.contains(wrap(lay.base + at + j)));
                        }
                        assert(lay.base + e <= 0x1_0000_0000_0000_0000);
                    }
                }
                return Some(e);
            }
        }
        k += 1;
    }
    None
}

fn all_ro(hs: &Vec<Rg>, c: u64, z: u64) -> (r: bool)
    requires c <= 0xffff_ffff, z <= 0xffff_ffff,
    ensures r ==> forall|lay: Layout, s0: MState| #[trigger] rgs_ok(hs@, lay, s0) ==> z == 0 || ro_upto(c as int, c + z, lay, s0),
{
    let mut o = c;
    while o < c + z
        invariant c <= o <= c + z, o <= 0xffff_ffff, c <= 0xffff_ffff, z <= 0xffff_ffff, forall|lay: Layout, s0: MState| #[trigger] rgs_ok(hs@, lay, s0) ==> o == c || ro_upto(c as int, o as int, lay, s0),
        decreases c + z - o,
    {
        let e = match rom_end(hs, o) { Some(e) => e, None => return false };
        let n = if e > c + z { c + z } else { e };
        proof {
            assert forall|lay: Layout, s0: MState| #[trigger] rgs_ok(hs@, lay, s0) implies ro_upto(c as int, n as int, lay, s0) by {
                assert(ro_upto(o as int, e as int, lay, s0));
                assert(o == c || ro_upto(c as int, o as int, lay, s0));
            }
        }
        o = n;
    }
    true
}

// ---- the caller's regions ----

/// The region `g` starts `c` bytes into `h`, and ends in it.
pub open spec fn sub_ok(ns: Seq<Node>, m: MS, h: Rg, g: Rg, c: u64) -> bool {
    &&& (forall|q: Rho| q.vars.len() >= V_CUT ==> #[trigger] val(ns, q, m.g@[g.p as int]) == wrap(q.vars[V_GPR + h.p] + c))
    &&& h.p < 16 && crate::tv_mem::para(h) && (g.x ==> h.x)
    &&& match (g.len, h.len) {
        (RLen::Reg(r), RLen::Reg(x)) => c == 0 && g.w == h.w && x < 16 && forall|q: Rho| q.vars.len() >= V_CUT ==> #[trigger] val(ns, q, m.g@[r as int]) == q.vars[V_GPR + x],
        (_, RLen::Reg(_)) => false,
        _ => exists|z: u64| #[trigger] size_is(ns, m, g, z) && c + z <= (if let RLen::Fix(n) = h.len { n as int } else { 1 }) * h.w,
    }
}

/// `sub_ok` in one state: `v` is the caller's registers at its entry.
#[verifier::spinoff_prover]
proof fn lemma_sub_at(r: Rg, g: Rg, c: u64, z: int, s0: MState, s: MState)
    requires
        c <= 0xffff_ffff, z == span(g, s), 0 <= z, s0.gpr[r.p as int] + rg_len(r, s0) * r.w <= 0x1_0000_0000_0000_0000, z > 0 ==> c + z <= rg_len(r, s0) * r.w,
        s.gpr[g.p as int] == wrap(s0.gpr[r.p as int] + c),
    ensures
        s.gpr[g.p as int] + z <= 0x1_0000_0000_0000_0000, z > 0 ==> s.gpr[g.p as int] == s0.gpr[r.p as int] + c, forall|b: u64| #[trigger] within(g, s, b) ==> rg_has(r, s0, b),
{
    let l = rg_len(r, s0) * r.w;
    if z > 0 { assert(wrap(s0.gpr[r.p as int] + c) == s0.gpr[r.p as int] + c); }
    assert forall|b: u64| #[trigger] within(g, s, b) implies rg_has(r, s0, b) by {}
}

#[verifier::spinoff_prover]
proof fn lemma_sub(hs: Seq<Rg>, stk: u64, off: u64, a: Arena, m: MS, g: Rg, h: usize, c: u64)
    requires g_ok(g), h < hs.len(), c <= 0xffff_ffff, sub_ok(a.ns@, m, hs[h as int], g, c), m.g@.len() == 16,
    ensures placed(hs, stk, off, a.ns@, m, g, Place::In { h, c }),
{
    let r = hs[h as int];
    assert forall|q: Rho, lay: Layout, s0: MState, s: MState| stk <= lay.stk && q.gs == hs && #[trigger] mrel(a.ns@, q, lay, s0, m, s) implies lies(hs, stk, off, g, Place::In { h, c }, lay, s0, s) by {
        assert(rg_ok(q.gs[h as int], lay, s0));
        assert(s.gpr[g.p as int] == val(a.ns@, q, m.g@[g.p as int]) && q.vars[V_GPR + r.p] == s0.gpr[r.p as int]);
        assert(par_ok(r, lay, s0));
        match (g.len, r.len) {
            (RLen::Reg(x), RLen::Reg(y)) => {
                assert(s.gpr[x as int] == val(a.ns@, q, m.g@[x as int]) && q.vars[V_GPR + y] == s0.gpr[y as int]);
                assert(span(g, s) == rg_len(r, s0) * r.w && span(g, s) >= 0);
            },
            _ => {
                let z = choose|z: u64| #[trigger] size_is(a.ns@, m, g, z) && c + z <= (if let RLen::Fix(n) = r.len { n as int } else { 1 }) * r.w;
                assert(span(g, s) == z);
            },
        }
        lemma_sub_at(r, g, c, span(g, s), s0, s);
    }
}

fn in_h(hs: &Vec<Rg>, a: &Arena, m: &MS, g: &Rg, z: Option<u64>, Ghost(stk): Ghost<u64>, Ghost(off): Ghost<u64>) -> (o: Option<Place>)
    requires a.wf(), m.g@.len() == 16, forall|i: int| 0 <= i < 16 ==> #[trigger] m.g@[i] < a.ns@.len(), g_ok(*g), z matches Some(z) ==> z <= 0xffff_ffff && size_is(a.ns@, *m, *g, z),
    ensures o matches Some(x) ==> placed(hs@, stk, off, a.ns@, *m, *g, x),
{
    let t = m.g[g.p];
    let l = lin(a, t, 4);
    let i = match (l.x, l.y) { (Some(i), None) => i, (None, Some(i)) => i, _ => return None };
    let v = match a.ns[i] { Node::Var(v) => v, _ => return None };
    if l.c > 0xffff_ffff { return None; }
    let mut k: usize = 0;
    while k < hs.len()
        invariant
            k <= hs@.len(), a.wf(), a.has(i), a.ns@[i as int] == Node::Var(v), t == m.g@[g.p as int], l.c <= 0xffff_ffff, m.g@.len() == 16, forall|i: int| 0 <= i < 16 ==> #[trigger] m.g@[i] < a.ns@.len(),
            g_ok(*g), z matches Some(z) ==> z <= 0xffff_ffff && size_is(a.ns@, *m, *g, z), forall|q: Rho| #[trigger] val(a.ns@, q, t) == wrap(val(a.ns@, q, i) + l.c),
        decreases hs@.len() - k,
    {
        let h = hs[k];
        if h.p < 16 && v == V_GPR + h.p && (h.x || !g.x) {
            let ok = match (g.len, h.len, z) {
                (RLen::Reg(r), RLen::Reg(x), _) => l.c == 0 && g.w == h.w && x < 16 && match a.ns[m.g[r]] { Node::Var(y) => y == V_GPR + x, _ => false },
                (_, RLen::Fix(n), Some(z)) => n <= 0xffff_ffff && {
                    proof { assert(0 <= n * h.w <= 0xffff_ffff * 0xff) by (nonlinear_arith) requires n <= 0xffff_ffff, h.w <= 0xff; }
                    l.c + z <= n * h.w as u64
                },
                (_, RLen::One, Some(z)) => l.c + z <= h.w as u64,
                _ => false,
            };
            if ok {
                proof {
                    assert forall|q: Rho| q.vars.len() >= V_CUT implies #[trigger] val(a.ns@, q, m.g@[g.p as int]) == wrap(q.vars[V_GPR + h.p] + l.c) by { assert(val(a.ns@, q, i) == q.vars[v as int]); }
                    if let Some(z) = z { assert(size_is(a.ns@, *m, *g, z)); }
                    lemma_sub(hs@, stk, off, *a, *m, *g, k, l.c);
                }
                return Some(Place::In { h: k, c: l.c });
            }
        }
        k += 1;
    }
    None
}

/// Where `g` is, and its size.
pub open spec fn pl_ok(hs: Seq<Rg>, stk: u64, off: u64, ns: Seq<Node>, m: MS, g: Rg, x: Pl) -> bool {
    placed(hs, stk, off, ns, m, g, x.x) && (x.z matches Some(z) ==> z <= 0xffff_ffff && size_is(ns, m, g, z))
}

/// Finds the region.
#[verifier::spinoff_prover]
pub fn place(hs: &Vec<Rg>, stk: u64, off: u64, a: &Arena, m: &MS, g: &Rg) -> (o: Option<Pl>)
    requires a.wf(), m.g@.len() == 16, forall|i: int| 0 <= i < 16 ==> #[trigger] m.g@[i] < a.ns@.len(), off <= stk,
    ensures o matches Some(x) ==> g_ok(*g) && pl_ok(hs@, stk, off, a.ns@, *m, *g, x),
{
    if g.p >= 16 || !(g.w == 1 || g.w == 2 || g.w == 4 || g.w == 8) { return None; }
    match g.len { RLen::Reg(r) => if r >= 16 { return None; }, RLen::Rom { .. } | RLen::Arg(_) => return None, _ => {} }
    let t = m.g[g.p];
    let zo = size_x(a, m, g);
    if let Some(z) = zo {
        if let Some(d) = rsp_down(a, t, stk) {
            if z <= d && d <= off && (!g.x || off - d >= 8) {
                proof {
                    assert forall|q: Rho, lay: Layout, s0: MState, s: MState| stk <= lay.stk && q.gs == hs@ && #[trigger] mrel(a.ns@, q, lay, s0, *m, s) implies lies(hs@, stk, off, *g, Place::Own { d }, lay, s0, s) by {
                        assert(s.gpr[g.p as int] == val(a.ns@, q, m.g@[g.p as int]));
                        assert(q.vars[3] == lay.rsp);
                    }
                }
                return Some(Pl { x: Place::Own { d }, z: zo });
            }
            return None;
        }
        if let Some(c) = off_base(a, t) {
            if !g.x && c <= 0xffff_ffff && z > 0 && all_ro(hs, c, z) {
                proof {
                    assert forall|q: Rho, lay: Layout, s0: MState, s: MState| stk <= lay.stk && q.gs == hs@ && #[trigger] mrel(a.ns@, q, lay, s0, *m, s) implies lies(hs@, stk, off, *g, Place::Ro, lay, s0, s) by {
                        assert(s.gpr[g.p as int] == val(a.ns@, q, m.g@[g.p as int]));
                        assert(q.vars[0] == lay.base);
                        assert(rgs_ok(hs@, lay, s0));
                        assert(ro_upto(c as int, c + z, lay, s0));
                    }
                }
                return Some(Pl { x: Place::Ro, z: zo });
            }
            return None;
        }
    }
    match in_h(hs, a, m, g, zo, Ghost(stk), Ghost(off)) { Some(x) => Some(Pl { x, z: zo }), None => None }
}

// ---- which do not meet ----

/// The regions share no byte, of which the first is one the callee writes.
pub open spec fn far(x: Pl, y: Pl) -> bool {
    match (x.x, y.x) {
        (Place::Own { d }, Place::Own { d: e }) => x.z is Some && y.z is Some && (e + x.z->Some_0 <= d || d + y.z->Some_0 <= e),
        (Place::In { h, c }, Place::In { h: i, c: e }) => h != i || x.z is Some && y.z is Some && (c + x.z->Some_0 <= e || e + y.z->Some_0 <= c),
        _ => true,
    }
}

pub fn far_x(x: Pl, y: Pl) -> (r: bool)
    ensures r ==> far(x, y),
{
    match (x.x, y.x, x.z, y.z) {
        (Place::Own { d }, Place::Own { d: e }, Some(m), Some(n)) => (m <= d && e <= d - m) || (n <= e && d <= e - n),
        (Place::Own { .. }, Place::Own { .. }, _, _) => false,
        (Place::In { h, c }, Place::In { h: i, c: e }, Some(m), Some(n)) => h != i || (m <= e && c <= e - m) || (n <= c && e <= c - n),
        (Place::In { h, .. }, Place::In { h: i, .. }, _, _) => h != i,
        _ => true,
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_far(hs: Seq<Rg>, stk: u64, off: u64, g: Rg, x: Pl, f: Rg, y: Pl, lay: Layout, s0: MState, s: MState, a: u64)
    requires
        rgs_ok(hs, lay, s0), stk <= lay.stk <= lay.rsp, lies(hs, stk, off, g, x.x, lay, s0, s), lies(hs, stk, off, f, y.x, lay, s0, s), far(x, y), g.x,
        forall|j: int| 0 <= j < lay.stk ==> s0.wr.contains(#[trigger] wrap((lay.rsp - lay.stk) as u64 + j)),
        x.z matches Some(z) ==> span(g, s) == z, y.z matches Some(z) ==> span(f, s) == z,
        within(g, s, a),
    ensures !within(f, s, a),
{
    if within(f, s, a) {
        if let Place::In { h, .. } = x.x {
            let r = hs[h as int];
            assert(rg_ok(r, lay, s0));
            assert(rg_has(r, s0, a));
            if let Place::In { h: i, .. } = y.x { assert(rg_has(hs[i as int], s0, a)); assert(apart(hs, s0)); }
            if y.x is Ro { assert(ro_at(s0, a)); }
        }
        if let Place::In { h: i, .. } = y.x { assert(rg_ok(hs[i as int], lay, s0)); assert(rg_has(hs[i as int], s0, a)); }
        if x.x is Own {
            let j = a - (lay.rsp - lay.stk);
            assert(wrap((lay.rsp - lay.stk) as u64 + j) == a);
            assert(s0.wr.contains(wrap((lay.rsp - lay.stk) as u64 + j)));
            assert(own(lay, a));
            if y.x is Ro { assert(ro_at(s0, a)); }
        }
    }
}

} // verus!
