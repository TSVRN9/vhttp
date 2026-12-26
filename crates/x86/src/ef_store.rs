//! Typed writes to a seen object (docs/x86/bytes.md §2): `ctmir::sem_eff_ev::set` on the symbolic state. The chunks go to the write log; the machine's own writes are
//! compared with it at the next cut.
#[cfg(verus_keep_ghost)]
use crate::abi_pass::byte_of;
#[cfg(verus_keep_ghost)]
use crate::abi_val::{mem_rd, rd_le};
#[cfg(verus_keep_ghost)]
use crate::alloc_rep::own;
#[cfg(verus_keep_ghost)]
use crate::ef_frame::{locs_of, thm_laid};
#[cfg(verus_keep_ghost)]
use crate::ef_leaf::whole_objs;
#[cfg(verus_keep_ghost)]
use crate::ef_mem::{base, lemma_rd_moved, lemma_target, private, put_rep, thm_store, wrote_at};
#[cfg(verus_keep_ghost)]
use crate::ef_past::{all_past, lemma_new, lemma_new_put};
#[cfg(verus_keep_ghost)]
use crate::ef_seg::{calm, cx_of, lemma_st_ext, mir_ok, on_copy, on_obj, reach, settled, told, told_own, twins, Bk};
#[cfg(verus_keep_ghost)]
use crate::ef_sim::Pt;
use crate::ef_state::SSt;
#[cfg(verus_keep_ghost)]
use crate::ef_state::{fr_ok, mark_ok, obs_ok, st_in, st_ok, virt};
#[cfg(verus_keep_ghost)]
use crate::ef_term::{kept, lemma_cks_kept, lemma_frs_kept, lemma_mark_same};
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::ef_way::amid;
#[cfg(verus_keep_ghost)]
use crate::ef_wrote::{lemma_rec_same, own_kept};
#[cfg(verus_keep_ghost)]
use crate::eff_abi::{byte_rep, bytes_rep, is_block, mem_rep, ptr_rep, seen, word_at, word_of};
#[cfg(verus_keep_ghost)]
use crate::state::{mapped, wrap, MState};
use crate::tv_mem::Wr;
#[cfg(verus_keep_ghost)]
use crate::tv_mem::{lemma_lmem_ext, lmem, log_in};
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{dec_pv, over, put_bytes, store, target, Cfg, EEnv, Mem, Pl, AB, PV};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::set;
use ctmir::mir::Ty;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ty::szal;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_xt::cx_ok;
use ctmir::sem_eff_xt::{x_szal, Cx};
use vstd::prelude::*;

verus! {

// ---- the log ----

pub open spec fn total(cs: Seq<Ck>) -> nat
    decreases cs.len(),
{
    if cs.len() == 0 { 0 } else { cs[0].n as nat + total(cs.drop_first()) }
}

/// `f`, from byte `o` on, has the bytes of the numbers and words in `cs`. No pointer to a private object is among them.
pub open spec fn holds(ns: Seq<Node>, q: Rho, cs: Seq<Ck>, f: spec_fn(int) -> u8, o: int) -> bool
    decreases cs.len(),
{
    cs.len() == 0 || holds1(ns, q, cs[0], f, o) && holds(ns, q, cs.drop_first(), f, o + cs[0].n)
}

pub open spec fn holds1(ns: Seq<Node>, q: Rho, c: Ck, f: spec_fn(int) -> u8, o: int) -> bool {
    !(c.k is Own) && !(c.k is Nil) && !(c.k is Any) && (term_of(c) matches Some(t) ==> forall|i: int| 0 <= i < c.n ==> f(o + i) == #[trigger] nth(val(ns, q, t), i))
}

/// `byte_of`, under a name that is not recursive: a quantifier matches on it whatever the fuel.
pub open spec fn nth(w: u64, i: int) -> u8 { byte_of(w, i) }

/// The term that the bytes of a chunk are.
pub open spec fn term_of(c: Ck) -> Option<usize> { match c.k { CK::Int(t) => Some(t), CK::Word(t) => Some(t), _ => None } }

/// `m1` is `m0` but for the `n` bytes at `x`, where it has `cs`.
pub open spec fn put_log(ns: Seq<Node>, q: Rho, cs: Seq<Ck>, m0: Map<u64, u8>, m1: Map<u64, u8>, x: u64, o: nat) -> bool {
    &&& m1.dom() == m0.dom() && forall|y: u64| !(x + o <= y < x + o + total(cs)) ==> #[trigger] m1[y] == m0[y]
    &&& holds(ns, q, cs, mem_rd(m1, x as int), o as int)
}

pub open spec fn has_all(m: Map<u64, u8>, x: u64, o: nat, n: nat) -> bool { forall|y: u64| x + o <= y < x + o + n ==> #[trigger] m.dom().contains(y) }

/// One write of `n` bytes of `t` at `y`.
pub proof fn lemma_put1(m: Map<u64, u8>, y: u64, n: nat, w: u64)
    requires n <= 8, y + n <= u64::MAX, forall|z: u64| y <= z < y + n ==> #[trigger] m.dom().contains(z),
    ensures ({
        let m2 = crate::state::put_bytes(m, y, n, w as nat);
        &&& m2.dom() == m.dom() && forall|z: u64| !(y <= z < y + n) ==> #[trigger] m2[z] == m[z]
        &&& forall|i: int| 0 <= i < n ==> m2[(y + i) as u64] == #[trigger] byte_of(w, i)
    }),
    decreases n,
{
    if n > 0 {
        let m1 = m.insert(y, (w % 256) as u8);
        assert(m1.dom() =~= m.dom());
        assert(wrap(y + 1) == y + 1);
        lemma_put1(m1, (y + 1) as u64, (n - 1) as nat, w / 256);
        let m2 = crate::state::put_bytes(m, y, n, w as nat);
        assert(m2 == crate::state::put_bytes(m1, (y + 1) as u64, (n - 1) as nat, (w / 256) as nat));
        assert forall|i: int| 0 <= i < n implies m2[(y + i) as u64] == #[trigger] byte_of(w, i) by {
            if i > 0 { assert(m2[(y + 1 + (i - 1)) as u64] == byte_of(w / 256, i - 1)); } else { assert(m2[y] == m1[y]); }
        }
    }
}

/// What later writes leave.
proof fn lemma_holds_same(ns: Seq<Node>, q: Rho, c: Ck, m1: Map<u64, u8>, m2: Map<u64, u8>, x: u64, o: nat, n: nat)
    requires holds1(ns, q, c, mem_rd(m1, x as int), o as int), x + o + c.n + n <= u64::MAX, forall|y: u64| !(x + o + c.n <= y < x + o + c.n + n) ==> #[trigger] m2[y] == m1[y],
    ensures holds1(ns, q, c, mem_rd(m2, x as int), o as int),
{
    if let Some(t) = term_of(c) {
        assert forall|i: int| 0 <= i < c.n implies mem_rd(m2, x as int)(o + i) == #[trigger] nth(val(ns, q, t), i) by {
            let y = (x + (o + i)) as u64;
            assert(wrap(x + (o + i)) == y);
            assert(m2[y] == m1[y]);
            assert(mem_rd(m1, x as int)(o + i) == nth(val(ns, q, t), i));
        }
    }
}

/// One chunk more in front.
proof fn lemma_put_more(ns: Seq<Node>, q: Rho, cs: Seq<Ck>, m0: Map<u64, u8>, m1: Map<u64, u8>, m2: Map<u64, u8>, x: u64, o: nat)
    requires
        cs.len() > 0, x + o + total(cs) <= u64::MAX, m1.dom() == m0.dom(), forall|y: u64| !(x + o <= y < x + o + cs[0].n) ==> #[trigger] m1[y] == m0[y],
        holds1(ns, q, cs[0], mem_rd(m1, x as int), o as int), put_log(ns, q, cs.drop_first(), m1, m2, x, (o + cs[0].n) as nat),
    ensures put_log(ns, q, cs, m0, m2, x, o),
{
    hide(holds1);
    lemma_holds_same(ns, q, cs[0], m1, m2, x, o, total(cs.drop_first()));
    assert forall|y: u64| !(x + o <= y < x + o + total(cs)) implies #[trigger] m2[y] == m0[y] by { assert(m2[y] == m1[y]); }
}

/// What the log is after the chunks from `from` on, `o` bytes past `x`.
pub open spec fn logged(n0: Seq<Node>, ns: Seq<Node>, cs: Seq<Ck>, log: Seq<Wr>, log2: Seq<Wr>, x: usize, o: nat) -> bool {
    forall|q: Rho| #![trigger lmem(n0, q, log)] val(n0, q, x) + o + total(cs) <= u64::MAX && has_all(lmem(n0, q, log), val(n0, q, x), o, total(cs))
        ==> put_log(ns, q, cs, lmem(n0, q, log), lmem(ns, q, log2), val(n0, q, x), o)
}

/// `m1` is `m0` but for the bytes of `c`, `o` past `x`.
pub open spec fn put_one(ns: Seq<Node>, q: Rho, c: Ck, m0: Map<u64, u8>, m1: Map<u64, u8>, x: u64, o: nat) -> bool {
    &&& m1.dom() == m0.dom() && forall|y: u64| !(x + o <= y < x + o + c.n) ==> #[trigger] m1[y] == m0[y]
    &&& holds1(ns, q, c, mem_rd(m1, x as int), o as int)
}

/// One more write in the log.
proof fn lemma_log1(ns: Seq<Node>, q: Rho, c: Ck, t: usize, l0: Seq<Wr>, w: Wr, x: u64, o: nat)
    requires
        term_of(c) == Some(t), w.t == t, w.n == c.n, c.n <= 8, val(ns, q, w.at) == x + o, x + o + c.n <= u64::MAX, has_all(lmem(ns, q, l0), x, o, c.n as nat),
    ensures put_one(ns, q, c, lmem(ns, q, l0), lmem(ns, q, l0.push(w)), x, o),
{
    hide(val);
    hide(byte_of);
    let (m0, m1, y) = (lmem(ns, q, l0), lmem(ns, q, l0.push(w)), (x + o) as u64);
    assert(l0.push(w).drop_last() =~= l0);
    assert(m1 == crate::state::put_bytes(m0, y, c.n as nat, val(ns, q, t) as nat));
    lemma_put1(m0, y, c.n as nat, val(ns, q, t));
    assert forall|i: int| 0 <= i < c.n implies mem_rd(m1, x as int)(o as int + i) == #[trigger] nth(val(ns, q, t), i) by {
        crate::ef_place::lemma_wrap_id((y + i) as u64);
        assert(x + (o as int + i) == (y + i) as u64);
        assert(m1[(y + i) as u64] == byte_of(val(ns, q, t), i));
    }
}

/// `m1` is `m0` but for the `n` bytes at `x + o`.
pub open spec fn but_there(m0: Map<u64, u8>, m1: Map<u64, u8>, x: u64, o: nat, n: nat) -> bool { m1.dom() == m0.dom() && forall|y: u64| !(x + o <= y < x + o + n) ==> #[trigger] m1[y] == m0[y] }

/// The log `l1` writes no other bytes than `l0` does, but for the `n` at `x + o`.
#[verifier::opaque]
pub open spec fn un_logged(ns0: Seq<Node>, ns: Seq<Node>, l0: Seq<Wr>, l1: Seq<Wr>, x: usize, o: nat, n: nat) -> bool {
    log_in(ns, l1) && forall|q: Rho| #![trigger lmem(ns0, q, l0)]
        val(ns0, q, x) + o + n <= u64::MAX && has_all(lmem(ns0, q, l0), val(ns0, q, x), o, n) ==> but_there(lmem(ns0, q, l0), lmem(ns, q, l1), val(ns0, q, x), o, n)
}

proof fn lemma_un_none(a0: Arena, a: Arena, l0: Seq<Wr>, x: usize, o: nat, n: nat)
    requires ext(a0, a), log_in(a0.ns@, l0),
    ensures un_logged(a0.ns@, a.ns@, l0, l0, x, o, n),
{
    reveal(un_logged);
    lemma_lmem_ext(a0, a, rho0(), l0);
    assert forall|q: Rho| #![trigger lmem(a0.ns@, q, l0)] but_there(lmem(a0.ns@, q, l0), lmem(a.ns@, q, l0), val(a0.ns@, q, x), o, n) by { lemma_lmem_ext(a0, a, q, l0); }
}

/// One more write there.
proof fn lemma_un_more(a0: Arena, a1: Arena, a: Arena, l0: Seq<Wr>, l1: Seq<Wr>, w: Wr, x: usize, o: nat, n: nat, k: nat)
    requires
        ext(a0, a1), ext(a1, a), a0.has(x), un_logged(a0.ns@, a1.ns@, l0, l1, x, o, n), crate::tv_mem::wr_in(a.ns@, w), w.n <= 8, k + w.n <= n,
        forall|q: Rho| #[trigger] val(a.ns@, q, w.at) == wrap(val(a0.ns@, q, x) + o + k),
    ensures un_logged(a0.ns@, a.ns@, l0, l1.push(w), x, o, n),
{
    reveal(un_logged);
    let l2 = l1.push(w);
    lemma_lmem_ext(a1, a, rho0(), l1);
    assert forall|i: int| 0 <= i < l2.len() implies crate::tv_mem::wr_in(a.ns@, #[trigger] l2[i]) by { if i < l1.len() { assert(l2[i] == l1[i]); } }
    assert forall|q: Rho| #![trigger lmem(a0.ns@, q, l0)] val(a0.ns@, q, x) + o + n <= u64::MAX && has_all(lmem(a0.ns@, q, l0), val(a0.ns@, q, x), o, n)
        implies but_there(lmem(a0.ns@, q, l0), lmem(a.ns@, q, l2), val(a0.ns@, q, x), o, n) by {
        lemma_lmem_ext(a1, a, q, l1);
        let (m0, m1, vx) = (lmem(a0.ns@, q, l0), lmem(a.ns@, q, l1), val(a0.ns@, q, x));
        assert(but_there(m0, m1, vx, o, n));
        let y = (vx + o + k) as u64;
        crate::ef_place::lemma_wrap_id(y);
        assert(val(a.ns@, q, w.at) == y);
        assert(l2.drop_last() =~= l1);
        assert forall|z: u64| y <= z < y + w.n implies #[trigger] m1.dom().contains(z) by { assert(m0.dom().contains(z)); }
        lemma_put1(m1, y, w.n as nat, val(a.ns@, q, w.t));
    }
}

/// **Bytes of no value**: `sem_eff` says of them only that they are undefined, so the memory of the machine may have there what it will. What it did write, as `hint` tells, is written here too: a copy of a
/// struct has the padding, and what was in it on the stack.
fn log_un(a: &mut Arena, log: &mut Vec<Wr>, x: usize, n: usize, o: usize, hint: &Vec<Wr>)
    requires old(a).wf(), old(a).has(x), log_in(old(a).ns@, old(log)@),
    ensures final(a).wf(), ext(*old(a), *final(a)), un_logged(old(a).ns@, final(a).ns@, old(log)@, final(log)@, x, o as nat, n as nat),
{
    let ghost (a0, l0) = (*a, log@);
    proof { lemma_ext(a0, a0); lemma_un_none(a0, a0, l0, x, o as nat, n as nat); }
    if n > 0xffff_ffff || o > 0xffff_ffff { return; }
    let mut i: usize = 0;
    while i < hint.len()
        invariant a.wf(), ext(a0, *a), a0.has(x), n <= 0xffff_ffff, o <= 0xffff_ffff, un_logged(a0.ns@, a.ns@, l0, log@, x, o as nat, n as nat),
        decreases hint.len() - i,
    {
        let w = hint[i];
        i += 1;
        if w.at >= a.ns.len() || w.t >= a.ns.len() || w.n > 8 { continue; }
        let d = match crate::tv_ret::x_off(a, w.at, x) { Some(d) => d, None => continue };
        // the bytes `j` of `w` that lie in the hole
        let mut j: u64 = 0;
        while j < w.n as u64
            invariant a.wf(), ext(a0, *a), a0.has(x), a.has(w.t), w.n <= 8, n <= 0xffff_ffff, o <= 0xffff_ffff, un_logged(a0.ns@, a.ns@, l0, log@, x, o as nat, n as nat),
            decreases w.n - j,
        {
            let at = d.wrapping_add(j);
            if at < o as u64 || at - o as u64 >= n as u64 { j += 1; continue; }
            let k = at - o as u64;
            let (r, z) = (w.n as u64 - j, n as u64 - k);
            let y: u64 = if r >= 8 && z >= 8 { 8 } else if r >= 4 && z >= 4 && j % 4 == 0 { 4 } else if r >= 2 && z >= 2 && j % 2 == 0 { 2 } else { 1 };
            let ghost (a3, l3) = (*a, log@);
            let t = if j == 0 { w.t } else { bin_c(a, Op::Shr, w.t, 8 * j, 8) };
            let ghost a4 = *a;
            proof { lemma_ext_trans(a0, a3, a4); lemma_ext(a0, a4); }
            let p = bin_c(a, Op::Add, x, at, 8);
            let e = Wr { at: p, n: y as u8, t };
            log.push(e);
            proof {
                lemma_ext(a4, *a);
                lemma_ext_trans(a3, a4, *a);
                lemma_ext_trans(a0, a4, *a);
                assert forall|q: Rho| #[trigger] val(a.ns@, q, p) == wrap(val(a0.ns@, q, x) + o + k) by { assert(val(a4.ns@, q, x) == val(a0.ns@, q, x)); }
                lemma_un_more(a0, a3, *a, l0, l3, e, x, o as nat, n as nat, k as nat);
            }
            j += y;
        }
    }
}

/// One chunk to the log.
fn log1(a: &mut Arena, log: &mut Vec<Wr>, x: usize, c: Ck, o: usize, hint: &Vec<Wr>) -> (r: bool)
    requires old(a).wf(), old(a).has(x), ck_in(old(a).ns@, c), log_in(old(a).ns@, old(log)@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)), r ==> log_in(final(a).ns@, final(log)@) && forall|q: Rho| #![trigger lmem(old(a).ns@, q, old(log)@)]
            val(old(a).ns@, q, x) + o + c.n <= u64::MAX && has_all(lmem(old(a).ns@, q, old(log)@), val(old(a).ns@, q, x), o as nat, c.n as nat)
                ==> put_one(final(a).ns@, q, c, lmem(old(a).ns@, q, old(log)@), lmem(final(a).ns@, q, final(log)@), val(old(a).ns@, q, x), o as nat),
{
    hide(op_val);
    hide(lmem);
    hide(has_all);
    let ghost (a0, l0) = (*a, log@);
    let t = match c.k {
        CK::Un => {
            log_un(a, log, x, c.n, o, hint);
            proof {
                reveal(un_logged);
                assert forall|q: Rho| #![trigger lmem(a0.ns@, q, l0)] val(a0.ns@, q, x) + o + c.n <= u64::MAX && has_all(lmem(a0.ns@, q, l0), val(a0.ns@, q, x), o as nat, c.n as nat)
                    implies put_one(a.ns@, q, c, lmem(a0.ns@, q, l0), lmem(a.ns@, q, log@), val(a0.ns@, q, x), o as nat) by { assert(but_there(lmem(a0.ns@, q, l0), lmem(a.ns@, q, log@), val(a0.ns@, q, x), o as nat, c.n as nat)); }
            }
            return true;
        },
        CK::Int(t) | CK::Word(t) => t,
        CK::Own { .. } | CK::Nil(_) | CK::Any => return false,
    };
    if !(c.n == 1 || c.n == 2 || c.n == 4 || c.n == 8) { return false; }
    let at = bin_c(a, Op::Add, x, o as u64, 8);
    let w = Wr { at, n: c.n as u8, t };
    log.push(w);
    proof {
        lemma_ext(a0, *a);
        lemma_lmem_ext(a0, *a, rho0(), l0);
        assert forall|k: int| 0 <= k < log@.len() implies crate::tv_mem::wr_in(a.ns@, #[trigger] log@[k]) by { if k < l0.len() { assert(log@[k] == l0[k]); } }
        assert forall|q: Rho| #![trigger lmem(a0.ns@, q, l0)] val(a0.ns@, q, x) + o + c.n <= u64::MAX && has_all(lmem(a0.ns@, q, l0), val(a0.ns@, q, x), o as nat, c.n as nat)
            implies put_one(a.ns@, q, c, lmem(a0.ns@, q, l0), lmem(a.ns@, q, log@), val(a0.ns@, q, x), o as nat) by {
            let vx = val(a0.ns@, q, x);
            lemma_lmem_ext(a0, *a, q, l0);
            assert(val(a.ns@, q, at) == vx + o) by { reveal(op_val); crate::ef_place::lemma_wrap_id((vx + o) as u64); }
            lemma_log1(a.ns@, q, c, t, l0, w, vx, o as nat);
        }
    }
    true
}

proof fn lemma_holds1_ext(a: Arena, b: Arena, q: Rho, c: Ck, f: spec_fn(int) -> u8, o: int)
    requires ext(a, b), ck_in(a.ns@, c), holds1(a.ns@, q, c, f, o),
    ensures holds1(b.ns@, q, c, f, o),
{
    lemma_ext(a, b);
    if let Some(t) = term_of(c) { assert(val(b.ns@, q, t) == val(a.ns@, q, t)); }
}

pub fn log_all(a: &mut Arena, log: &mut Vec<Wr>, x: usize, cs: &Vec<Ck>, from: usize, o: usize, hint: &Vec<Wr>) -> (r: bool)
    requires old(a).wf(), old(a).has(x), cks_in(old(a).ns@, cs@), log_in(old(a).ns@, old(log)@), from <= cs@.len(),
    ensures final(a).wf(), ext(*old(a), *final(a)), r ==> log_in(final(a).ns@, final(log)@) && logged(old(a).ns@, final(a).ns@, cs@.skip(from as int), old(log)@, final(log)@, x, o as nat),
    decreases cs@.len() - from,
{
    hide(holds1);
    hide(lmem);
    hide(val);
    let ghost (a0, l0, cf) = (*a, log@, cs@.skip(from as int));
    if from == cs.len() {
        proof { lemma_ext(a0, *a); assert(cf =~= seq![]); }
        return true;
    }
    let c = cs[from];
    assert(ck_in(a0.ns@, c));
    if c.n > usize::MAX - o { return false; }
    if !log1(a, log, x, c, o, hint) { return false; }
    let ghost (a1, l1) = (*a, log@);
    proof { lemma_cks_ext(a0, a1, arbitrary(), arbitrary(), cs@, seq![]); lemma_ext(a0, a1); }
    if !log_all(a, log, x, cs, from + 1, o + c.n, hint) { return false; }
    proof {
        lemma_ext_trans(a0, a1, *a);
        lemma_ext(a1, *a);
        let d = cs@.skip(from + 1);
        assert(cf[0] == c && cf.drop_first() =~= d);
        assert forall|q: Rho| #![trigger lmem(a0.ns@, q, l0)] val(a0.ns@, q, x) + o + total(cf) <= u64::MAX && has_all(lmem(a0.ns@, q, l0), val(a0.ns@, q, x), o as nat, total(cf))
            implies put_log(a.ns@, q, cf, lmem(a0.ns@, q, l0), lmem(a.ns@, q, log@), val(a0.ns@, q, x), o as nat) by {
            let (m0, m1, m2, vx) = (lmem(a0.ns@, q, l0), lmem(a1.ns@, q, l1), lmem(a.ns@, q, log@), val(a0.ns@, q, x));
            assert(total(cf) == c.n + total(d));
            assert(val(a1.ns@, q, x) == vx);
            assert(put_one(a1.ns@, q, c, m0, m1, vx, o as nat));
            assert(holds1(a.ns@, q, c, mem_rd(m1, vx as int), o as int)) by { lemma_holds1_ext(a1, *a, q, c, mem_rd(m1, vx as int), o as int); }
            assert(put_log(a.ns@, q, d, m1, m2, vx, (o + c.n) as nat));
            lemma_put_more(a.ns@, q, cf, m0, m1, m2, vx, o as nat);
        }
    }
    true
}

// ---- the relation ----

/// A `Word` chunk begins at a multiple of 8.
pub open spec fn even(cs: Seq<Ck>, o: nat) -> bool
    decreases cs.len(),
{
    cs.len() == 0 || (cs[0].k is Word ==> o % 8 == 0) && even(cs.drop_first(), (o + cs[0].n) as nat)
}

/// One byte of a chunk.
proof fn lemma_holds_at(ns: Seq<Node>, q: Rho, c: Ck, t: usize, g: spec_fn(int) -> u8, o: int, k: int)
    requires holds1(ns, q, c, g, o), term_of(c) == Some(t), 0 <= k < c.n,
    ensures g(o + k) == byte_of(val(ns, q, t), k),
{
    assert(term_of(c) is Some);
    assert(term_of(c)->Some_0 == t);
    assert(forall|i: int| 0 <= i < c.n ==> g(o + i) == #[trigger] nth(val(ns, q, t), i));
    assert(g(o + k) == nth(val(ns, q, t), k));
    assert(nth(val(ns, q, t), k) == byte_of(val(ns, q, t), k));
}

/// `lemma_bytes` in a chunk that is a word.
proof fn lemma_bytes_word(v: Vw, ns: Seq<Node>, q: Rho, c: Ck, t: usize, b: Seq<AB>, bs: Seq<AB>, o: nat, u: Seq<AB>, ph: nat, d: nat, f: spec_fn(int) -> u8, g: spec_fn(int) -> u8, i: int)
    requires
        c.k == CK::Word(t), c.n == 8, o % 8 == 0, (ph + d) % 8 == 0, ck_ok(v, ns, q, c, b), holds1(ns, q, c, g, o as int), o + 8 <= bs.len(), b == bs.subrange(o as int, (o + 8) as int), d + bs.len() <= u.len(),
        forall|k: int| 0 <= k < bs.len() ==> #[trigger] u[d + k] == bs[k], forall|k: int| 0 <= k < bs.len() ==> #[trigger] g(k) == f(d + k), o <= i < o + 8,
    ensures byte_rep(v.kn, v.mem, v.l, u, ph, d + i, f),
{
    hide(ptr_rep);
    hide(val);
    let rd = |k: int| byte_of(val(ns, q, t), k);
    assert(byte_rep(v.kn, v.mem, v.l, b, 0, i - o, rd));
    assert(b[i - o] == u[d + i]) by { assert(b[i - o] == bs[i]); assert(u[d + i] == bs[i]); }
    assert forall|k: int| 0 <= k < 8 implies f(d + o + k) == #[trigger] rd(k) by { lemma_holds_at(ns, q, c, t, g, o as int, k); assert(g(o + k) == f(d + (o + k))); }
    assert forall|k: int| 0 <= k < 8 implies #[trigger] b[k] == u[d + o + k] by { assert(b[k] == bs[o + k]); assert(u[d + (o + k)] == bs[o + k]); }
    lemma_word_in(b, u, ph, d, o, i, rd, f, g);
}

/// Each byte of a value that the machine's memory holds as `cs`, byte `o` on, in an object with the bytes `u`.
pub proof fn lemma_bytes(v: Vw, ns: Seq<Node>, q: Rho, cs: Seq<Ck>, bs: Seq<AB>, o: nat, u: Seq<AB>, ph: nat, d: nat, f: spec_fn(int) -> u8, g: spec_fn(int) -> u8, i: int)
    requires
        o <= bs.len(), cks_ok(v, ns, q, cs, bs.skip(o as int)), holds(ns, q, cs, g, o as int), even(cs, o), (ph + d) % 8 == 0 || forall|k: int| 0 <= k < cs.len() ==> !((#[trigger] cs[k]).k is Word),
        d + bs.len() <= u.len(), forall|k: int| 0 <= k < bs.len() ==> #[trigger] u[d + k] == bs[k], forall|k: int| 0 <= k < bs.len() ==> #[trigger] g(k) == f(d + k), o <= i < bs.len(),
    ensures byte_rep(v.kn, v.mem, v.l, u, ph, d + i, f),
    decreases cs.len(),
{
    hide(ptr_rep);
    hide(val);
    let r = bs.skip(o as int);
    assert(cs.len() > 0);
    let (c, n) = (cs[0], cs[0].n as int);
    assert(holds1(ns, q, c, g, o as int));
    assert(r.len() == bs.len() - o && ck_ok(v, ns, q, c, r.take(n)));
    if i < o + n {
        let b = r.take(n);
        assert(b[i - o] == bs[i] && u[d + i] == bs[i] && g(i) == f(d + i));
        match c.k {
            CK::Un => { assert(b[i - o] is Un); },
            CK::Int(t) => { assert(b[i - o] is Un || b[i - o] == AB::By(byte_of(val(ns, q, t), i - o), None)); lemma_holds_at(ns, q, c, t, g, o as int, i - o); assert(o as int + (i - o) == i); },
            CK::Word(t) => {
                assert(b =~= bs.subrange(o as int, (o + 8) as int));
                lemma_bytes_word(v, ns, q, c, t, b, bs, o, u, ph, d, f, g, i);
            },
            _ => {},
        }
    } else {
        assert(r.skip(n) =~= bs.skip(o + n));
        assert forall|k: int| 0 <= k < cs.len() - 1 && !((ph + d) % 8 == 0) implies !((#[trigger] cs.drop_first()[k]).k is Word) by { assert(cs[k + 1] == cs.drop_first()[k]); }
        lemma_bytes(v, ns, q, cs.drop_first(), bs, (o + n) as nat, u, ph, d, f, g, i);
    }
}

proof fn lemma_word_no(ph: nat, d: nat, o: nat, i: int)
    requires o <= i < o + 8, (ph + d) % 8 == 0, o % 8 == 0,
    ensures word_of(ph, d + i) == d + o, word_of(0, i - o) == 0,
{
    assert((ph + (d + i)) % 8 == i - o);
}

/// The word of the object around a byte of a `Word` chunk is that chunk.
proof fn lemma_word_in(b: Seq<AB>, u: Seq<AB>, ph: nat, d: nat, o: nat, i: int, rd: spec_fn(int) -> u8, f: spec_fn(int) -> u8, g: spec_fn(int) -> u8)
    requires
        b.len() == 8, o <= i < o + 8, (ph + d) % 8 == 0, o % 8 == 0, d + o + 8 <= u.len(), forall|k: int| 0 <= k < 8 ==> #[trigger] b[k] == u[d + o + k],
        forall|k: int| 0 <= k < 8 ==> f(d + o + k) == #[trigger] rd(k),
    ensures word_at(u, ph, d + i) == word_at(b, 0, i - o), rd_le(f, word_of(ph, d + i), 8) == rd_le(rd, word_of(0, i - o), 8),
{
    hide(rd_le);
    hide(word_of);
    lemma_word_no(ph, d, o, i);
    assert(u.subrange((d + o) as int, (d + o + 8) as int) =~= b.subrange(0, 8));
    lemma_rd_moved(f, rd, (d + o) as int, 0, 8);
}

/// **After the store the memories are related.**
proof fn lemma_seen_put(v: Vw, ns: Seq<Node>, q: Rho, s: MState, t: MState, p: PV, bs: Seq<AB>, al: nat, strict: bool, x: u64, cs: Seq<Ck>)
    requires
        mem_rep(v.kn, v.mem, v.l, s), whole_objs(v.mem), bs.len() > 0, ptr_rep(v.kn, v.mem, v.l, p, x as nat), store(strict, v.mem, p, bs, al) is Ok,
        cks_ok(v, ns, q, cs, bs), t.wr == s.wr, put_log(ns, q, cs, s.mem, t.mem, x, 0), total(cs) == bs.len(), even(cs, 0),
        al % 8 == 0 || forall|k: int| 0 <= k < cs.len() ==> !((#[trigger] cs[k]).k is Word),
    ensures ({
        let m2 = store(strict, v.mem, p, bs, al)->Ok_0;
        mem_rep(v.kn, m2, v.l, t) && whole_objs(m2) && forall|p2: PV, y: nat| #[trigger] ptr_rep(v.kn, m2, v.l, p2, y) == ptr_rep(v.kn, v.mem, v.l, p2, y)
    }),
{
    hide(mem_rep);
    hide(ptr_rep);
    hide(byte_rep);
    hide(cks_ok);
    hide(holds);
    let n = bs.len();
    let m2 = store(strict, v.mem, p, bs, al)->Ok_0;
    lemma_target(v.kn, v.mem, v.l, s, p, n, x as nat);
    let (id, d) = target(v.mem, p, n)->Some_0;
    let (o, a) = (v.mem.objs[id as int], base(v.mem, p, x as nat));
    let (f, g, u) = (mem_rd(t.mem, a), mem_rd(t.mem, x as int), m2.objs[id as int].bytes);
    assert(o.addr + d == p.addr);
    if al % 8 == 0 { crate::ef_load::lemma_aligned(p.addr, al); }
    assert forall|i: int| d <= i < d + n implies #[trigger] byte_rep(v.kn, v.mem, v.l, u, o.addr, i, f) by {
        assert(bs.skip(0) =~= bs);
        assert forall|k: int| 0 <= k < n implies #[trigger] g(k) == f(d + k) by { assert(x + k == a + (d + k)); }
        lemma_bytes(v, ns, q, cs, bs, 0, u, o.addr, d, f, g, i - d);
    }
    thm_store(v.kn, v.mem, v.l, s, t, strict, p, bs, al, x as nat);
}

pub proof fn lemma_total(v: Vw, ns: Seq<Node>, q: Rho, cs: Seq<Ck>, bs: Seq<AB>)
    requires cks_ok(v, ns, q, cs, bs),
    ensures total(cs) == bs.len(),
    decreases cs.len(),
{
    hide(ck_ok);
    if cs.len() > 0 { lemma_total(v, ns, q, cs.drop_first(), bs.skip(cs[0].n as int)); }
}

/// The allocator's bytes are its own in the state of the log too.
proof fn lemma_own_eq(s: MState, t: MState, hp: u64, a: int)
    requires hp + 4096 <= u64::MAX, t.mem.dom() == s.mem.dom(), t.wr == s.wr, forall|x: u64| #[trigger] own(s, hp, x as int) ==> t.mem[x] == s.mem[x], own(s, hp, a),
    ensures own(t, hp, a),
{
    assert(own_kept(s, t, hp));
    if !(hp <= a < hp + 4096) {
        let b = choose|b: int| 0 <= b < 64 && #[trigger] crate::alloc_rep::in_stk(s, hp, b, a);
        lemma_rec_same(s, t, hp, b, 1);
        lemma_rec_same(s, t, hp, b, 3);
        lemma_rec_same(s, t, hp, b, 5);
        assert(crate::alloc_rep::in_stk(t, hp, b, a));
    }
}

pub fn evens(cs: &Vec<Ck>, from: usize, o: usize) -> (r: bool)
    requires from <= cs@.len(),
    ensures r ==> even(cs@.skip(from as int), o as nat),
    decreases cs@.len() - from,
{
    let ghost cf = cs@.skip(from as int);
    if from == cs.len() { return true; }
    let c = cs[from];
    assert(cf[0] == c && cf.drop_first() =~= cs@.skip(from + 1));
    if c.n > usize::MAX - o || matches!(c.k, CK::Word(_)) && o % 8 != 0 { return false; }
    evens(cs, from + 1, o + c.n)
}

pub fn no_word(cs: &Vec<Ck>) -> (r: bool)
    ensures r ==> forall|k: int| 0 <= k < cs@.len() ==> !((#[trigger] cs@[k]).k is Word),
{
    let mut i: usize = 0;
    while i < cs.len()
        invariant i <= cs@.len(), forall|k: int| 0 <= k < i ==> !((#[trigger] cs@[k]).k is Word),
        decreases cs@.len() - i,
    {
        if matches!(cs[i].k, CK::Word(_)) { return false; }
        i += 1;
    }
    true
}

/// `r` is `st` with another log.
pub open spec fn log_st(st: SSt, r: SSt) -> bool { r.frs == st.frs && r.obs == st.obs && r.mark == st.mark }

/// **`src` written at the machine's word `x`** as a value of type `ty`: `sem_eff_ev::set`. Refused: a pointer to a private object (it must be seen first), a word that may be a
/// pointer off a multiple of 8, and numbers of 3, 5, 6 or 7 bytes.
pub fn write_seen(a: &mut Arena, c: &Cx, st: SSt, x: usize, src: &Vec<Ck>, ty: Ty) -> (r: Option<SSt>)
    requires old(a).wf(), old(a).has(x), cx_ok(*c), st_in(old(a).ns@, st), cks_in(old(a).ns@, src@),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r matches Some(st2) ==> st_in(final(a).ns@, st2) && forall|b: Bk, v: Vw, p: Pt, e: EEnv, pl: Pl, bs: Seq<AB>|
            #![trigger mir_ok(old(a).ns@, st, b, v, p), set(*c.m, e, v.mem, pl, bs)]
            mir_ok(old(a).ns@, st, b, v, p) && pk_ok(v, old(a).ns@, b.q, PK::Word(x), pl.p) && cks_ok(v, old(a).ns@, b.q, src@, bs) && pl.ty == ty
                ==> (set(*c.m, e, v.mem, pl, bs) matches Ok(m2) ==> mir_ok(final(a).ns@, st2, b, Vw { mem: m2, ..v }, amid(p, p.ch, m2, p.c.stk.last()))),
{
    let (n, al) = x_szal(c, ty)?;
    if n == 0 || !evens(src, 0, 0) || !(al % 8 == 0 || no_word(src)) { return None; }
    let ghost a0 = *a;
    let SSt { frs, obs, mut log, mark, hint } = st;
    if !log_all(a, &mut log, x, src, 0, 0, &hint) { return None; }
    let r = SSt { frs, obs, log, mark, hint };
    proof {
        assert(src@.skip(0) =~= src@);
        lemma_st_ext(a0, *a, arbitrary(), arbitrary(), st, arbitrary());
        assert forall|b: Bk, v: Vw, p: Pt, e: EEnv, pl: Pl, bs: Seq<AB>| #![trigger mir_ok(a0.ns@, st, b, v, p), set(*c.m, e, v.mem, pl, bs)]
            mir_ok(a0.ns@, st, b, v, p) && pk_ok(v, a0.ns@, b.q, PK::Word(x), pl.p) && cks_ok(v, a0.ns@, b.q, src@, bs) && pl.ty == ty && set(*c.m, e, v.mem, pl, bs) is Ok implies
            mir_ok(a.ns@, r, b, Vw { mem: set(*c.m, e, v.mem, pl, bs)->Ok_0, ..v }, amid(p, p.ch, set(*c.m, e, v.mem, pl, bs)->Ok_0, p.c.stk.last())) by {
            lemma_write_seen(a0, *a, st, r, b, v, p, *c.m, e, pl, bs, x, src@);
        }
    }
    Some(r)
}

/// `lemma_write_seen` for a write of raw bytes, at any alignment that the place has.
pub proof fn lemma_write_raw(a0: Arena, a: Arena, st: SSt, r: SSt, b: Bk, v: Vw, p: Pt, z: PV, bs: Seq<AB>, al: nat, x: usize, src: Seq<Ck>)
    requires
        ext(a0, a), a0.has(x), st_in(a0.ns@, st), cks_in(a0.ns@, src), mir_ok(a0.ns@, st, b, v, p), ptr_rep(v.kn, v.mem, v.l, z, val(a0.ns@, b.q, x) as nat), cks_ok(v, a0.ns@, b.q, src, bs),
        store(false, v.mem, z, bs, al) is Ok, bs.len() > 0, al % 8 == 0 || forall|k: int| 0 <= k < src.len() ==> !((#[trigger] src[k]).k is Word), even(src, 0), log_st(st, r), logged(a0.ns@, a.ns@, src, st.log@, r.log@, x, 0),
    ensures mir_ok(a.ns@, r, b, Vw { mem: store(false, v.mem, z, bs, al)->Ok_0, ..v }, crate::ef_back::p_mem(p, store(false, v.mem, z, bs, al)->Ok_0)),
{
    hide(st_ok);
    hide(logged);
    let (y, q) = (cx_of(b, v), b.q);
    let m2 = store(false, v.mem, z, bs, al)->Ok_0;
    assert(st_ok(y, a0.ns@, q, st, p.c));
    lemma_st_facts(y, a0.ns@, q, st, p.c);
    lemma_write_st(a0, a, y, q, st, r, p.c, z, bs, al, false, x, src);
    let (id, d) = target(v.mem, z, bs.len())->Some_0;
    lemma_seen_rest(a0.ns@, a.ns@, st, r, b, v, p, id, d, bs, val(a0.ns@, q, x), bs.len(), src);
}

/// `write_seen` for one pair.
proof fn lemma_write_seen(a0: Arena, a: Arena, st: SSt, r: SSt, b: Bk, v: Vw, p: Pt, m: ctmir::mir::MirCrate, e: EEnv, pl: Pl, bs: Seq<AB>, x: usize, src: Seq<Ck>)
    requires
        ext(a0, a), a0.has(x), st_in(a0.ns@, st), cks_in(a0.ns@, src), mir_ok(a0.ns@, st, b, v, p), ptr_rep(v.kn, v.mem, v.l, pl.p, val(a0.ns@, b.q, x) as nat), cks_ok(v, a0.ns@, b.q, src, bs),
        set(m, e, v.mem, pl, bs) is Ok, szal(m, pl.ty) matches Some((n, al)) && n > 0 && (al % 8 == 0 || forall|k: int| 0 <= k < src.len() ==> !((#[trigger] src[k]).k is Word)),
        even(src, 0), log_st(st, r), logged(a0.ns@, a.ns@, src, st.log@, r.log@, x, 0),
    ensures mir_ok(a.ns@, r, b, Vw { mem: set(m, e, v.mem, pl, bs)->Ok_0, ..v }, amid(p, p.ch, set(m, e, v.mem, pl, bs)->Ok_0, p.c.stk.last())),
{
    hide(st_ok);
    hide(logged);
    let (y, q) = (cx_of(b, v), b.q);
    let (n, al) = szal(m, pl.ty)->Some_0;
    let m2 = set(m, e, v.mem, pl, bs)->Ok_0;
    let vx = val(a0.ns@, q, x);
    assert(st_ok(y, a0.ns@, q, st, p.c));
    lemma_st_facts(y, a0.ns@, q, st, p.c);
    assert(store(e.strict, v.mem, pl.p, bs, al) == Ok::<Mem, ctmir::sem_eff::Er>(m2) && bs.len() == n);
    lemma_write_st(a0, a, y, q, st, r, p.c, pl.p, bs, al, e.strict, x, src);
    let (id, d) = target(v.mem, pl.p, n)->Some_0;
    lemma_seen_rest(a0.ns@, a.ns@, st, r, b, v, p, id, d, bs, vx, n, src);
    assert(p.c.stk.update(p.c.stk.len() - 1, p.c.stk.last()) =~= p.c.stk);
    assert(amid(p, p.ch, m2, p.c.stk.last()).c == Cfg { mem: m2, ..p.c });
}

pub proof fn lemma_st_facts(y: crate::ef_state::Cx, ns: Seq<Node>, q: Rho, st: SSt, c: Cfg)
    requires st_ok(y, ns, q, st, c),
    ensures c.mem == y.v.mem, mem_rep(y.v.kn, y.v.mem, y.v.l, virt(y, ns, q, st.log@)), whole_objs(y.v.mem),
{
}

/// The memory after the write, and where the write was.
proof fn lemma_write_mem(v: Vw, ns: Seq<Node>, q: Rho, s: MState, t: MState, p: PV, bs: Seq<AB>, al: nat, strict: bool, x: u64, cs: Seq<Ck>)
    requires
        mem_rep(v.kn, v.mem, v.l, s), whole_objs(v.mem), bs.len() > 0, ptr_rep(v.kn, v.mem, v.l, p, x as nat), store(strict, v.mem, p, bs, al) is Ok, cks_ok(v, ns, q, cs, bs), t.wr == s.wr,
        x + total(cs) <= u64::MAX && has_all(s.mem, x, 0, total(cs)) ==> put_log(ns, q, cs, s.mem, t.mem, x, 0), total(cs) == bs.len(), even(cs, 0),
        al % 8 == 0 || forall|k: int| 0 <= k < cs.len() ==> !((#[trigger] cs[k]).k is Word),
    ensures ({
        let m2 = store(strict, v.mem, p, bs, al)->Ok_0;
        let (id, d) = target(v.mem, p, bs.len())->Some_0;
        let o = v.mem.objs[id as int];
        &&& mem_rep(v.kn, m2, v.l, t) && whole_objs(m2) && kept(v, Vw { mem: m2, ..v })
        &&& target(v.mem, p, bs.len()) is Some && m2 == put_bytes(v.mem, id, d, bs) && id < v.mem.objs.len() && !private(v.mem, v.l, id) && o.wr && o.live && d + bs.len() <= o.size
        &&& (v.l.at)(id) is Some && x == (v.l.at)(id)->Some_0 + d && x + bs.len() <= u64::MAX && put_log(ns, q, cs, s.mem, t.mem, x, 0)
    }),
{
    hide(mem_rep);
    hide(ptr_rep);
    hide(cks_ok);
    hide(put_log);
    let n = bs.len();
    let m2 = store(strict, v.mem, p, bs, al)->Ok_0;
    lemma_target(v.kn, v.mem, v.l, s, p, n, x as nat);
    assert(has_all(s.mem, x, 0, n)) by { assert forall|z: u64| x + 0 <= z < x + 0 + n implies #[trigger] s.mem.dom().contains(z) by { assert(s.mem.dom().contains(wrap(x + (z - x)))); } }
    lemma_seen_put(v, ns, q, s, t, p, bs, al, strict, x, cs);
    assert forall|k: int| 0 <= k < v.mem.objs.len() implies (#[trigger] m2.objs[k]).addr == v.mem.objs[k].addr && (m2.objs[k].live ==> v.mem.objs[k].live) by {}
}

/// The state after the write, and where the write was.
proof fn lemma_write_st(a0: Arena, a: Arena, y: crate::ef_state::Cx, q: Rho, st: SSt, r: SSt, c: Cfg, p: PV, bs: Seq<AB>, al: nat, strict: bool, x: usize, src: Seq<Ck>)
    requires
        ext(a0, a), a0.has(x), st_in(a0.ns@, st), cks_in(a0.ns@, src), st_ok(y, a0.ns@, q, st, c), ptr_rep(y.v.kn, y.v.mem, y.v.l, p, val(a0.ns@, q, x) as nat), cks_ok(y.v, a0.ns@, q, src, bs),
        store(strict, y.v.mem, p, bs, al) is Ok, bs.len() > 0, al % 8 == 0 || forall|k: int| 0 <= k < src.len() ==> !((#[trigger] src[k]).k is Word),
        even(src, 0), log_st(st, r), logged(a0.ns@, a.ns@, src, st.log@, r.log@, x, 0),
    ensures ({
        let m2 = store(strict, y.v.mem, p, bs, al)->Ok_0;
        let (id, d) = target(y.v.mem, p, bs.len())->Some_0;
        let (o, vx) = (y.v.mem.objs[id as int], val(a0.ns@, q, x));
        &&& st_ok(crate::ef_state::Cx { v: Vw { mem: m2, ..y.v }, ..y }, a.ns@, q, r, Cfg { mem: m2, ..c })
        &&& target(y.v.mem, p, bs.len()) is Some && m2 == put_bytes(y.v.mem, id, d, bs) && id < y.v.mem.objs.len() && !private(y.v.mem, y.v.l, id) && o.wr && o.live && d + bs.len() <= o.size
        &&& (y.v.l.at)(id) is Some && vx == (y.v.l.at)(id)->Some_0 + d && vx + bs.len() <= u64::MAX && total(src) == bs.len()
        &&& put_log(a.ns@, q, src, lmem(a0.ns@, q, st.log@), lmem(a.ns@, q, r.log@), vx, 0)
    }),
{
    hide(lmem);
    hide(mem_rep);
    hide(fr_ok);
    hide(obs_ok);
    hide(kept);
    hide(store);
    let v = y.v;
    let (s, t, vx, n) = (virt(y, a0.ns@, q, st.log@), virt(y, a.ns@, q, r.log@), val(a0.ns@, q, x), bs.len());
    let m2 = store(strict, v.mem, p, bs, al)->Ok_0;
    let v2 = Vw { mem: m2, ..v };
    lemma_st_ext(a0, a, y, q, st, c);
    lemma_cks_ext(a0, a, v, q, src, bs);
    lemma_total(v, a0.ns@, q, src, bs);
    let (id, d) = target(v.mem, p, n)->Some_0;
    lemma_write_mem(v, a.ns@, q, s, t, p, bs, al, strict, vx, src);
    lemma_frs_kept(v, v2, a.ns@, q, st.frs@, c.stk, y.low.len() as int);
    lemma_mark_same(v, v2, st, r, c.stk, c.stk, y.low.len());
    lemma_seen_obs(v, m2, a.ns@, q, st, id, d, bs);
}

/// The private objects are as they were.
proof fn lemma_seen_obs(v: Vw, m2: Mem, ns: Seq<Node>, q: Rho, st: SSt, id: nat, d: nat, bs: Seq<AB>)
    requires obs_ok(v, ns, q, st.obs@), id < v.mem.objs.len(), !private(v.mem, v.l, id), m2 == put_bytes(v.mem, id, d, bs), kept(v, Vw { mem: m2, ..v }),
    ensures obs_ok(Vw { mem: m2, ..v }, ns, q, st.obs@),
{
    hide(cks_ok);
    hide(kept);
    let v2 = Vw { mem: m2, ..v };
    assert forall|j: int| 0 <= j < st.obs@.len() implies private(m2, v2.l, #[trigger] v2.ob[j]) && (st.obs@[j].live ==> m2.objs[v2.ob[j] as int].live) && m2.objs[v2.ob[j] as int].align == st.obs@[j].al
        && (st.obs@[j].live ==> cks_ok(v2, ns, q, st.obs@[j].cs@, m2.objs[v2.ob[j] as int].bytes)) by {
        assert(private(v.mem, v.l, v.ob[j]));
        if st.obs@[j].live { lemma_cks_kept(v, v2, ns, q, st.obs@[j].cs@, v.mem.objs[v.ob[j] as int].bytes); }
    }
}

/// The bytes of a seen object that MIR may write, the machine may write.
proof fn lemma_seen_wr(kn: crate::eff_abi::Known, mem: Mem, l: crate::eff_abi::Lie, s: MState, id: nat, y: u64)
    requires mem_rep(kn, mem, l, s), seen(mem, l, id), mem.objs[id as int].wr, (l.at)(id)->Some_0 <= y < (l.at)(id)->Some_0 + mem.objs[id as int].size,
    ensures s.wr.contains(y),
{
    let a = (l.at)(id)->Some_0;
    assert(wrap(a as u64 + (y - a)) == y);
}

/// What `mir_ok` says beside `st_ok`.
proof fn lemma_seen_rest(n0: Seq<Node>, ns: Seq<Node>, st: SSt, r: SSt, b: Bk, v: Vw, p: Pt, id: nat, d: nat, bs: Seq<AB>, x: u64, n: nat, src: Seq<Ck>)
    requires
        crate::ef_seg::kept(n0, st, b), told(v, p.ch.nu, lmem(n0, b.q, st.log@)), calm(b, v), reach(b, v), settled(b.f, v, p.ch, p.c), p.c.mem == v.mem, v.kn == b.kn,
        id < v.mem.objs.len(), !private(v.mem, v.l, id), v.mem.objs[id as int].wr, v.mem.objs[id as int].live, d + n <= v.mem.objs[id as int].size,
        mem_rep(v.kn, v.mem, v.l, virt(cx_of(b, v), n0, b.q, st.log@)), (v.l.at)(id) is Some, x == (v.l.at)(id)->Some_0 + d, x + n <= u64::MAX, total(src) == n,
        put_log(ns, b.q, src, lmem(n0, b.q, st.log@), lmem(ns, b.q, r.log@), x, 0),
    ensures ({
        let m2 = put_bytes(v.mem, id, d, bs);
        let v2 = Vw { mem: m2, ..v };
        crate::ef_seg::kept(ns, r, b) && told(v2, p.ch.nu, lmem(ns, b.q, r.log@)) && told_own(v2, p.ch.nu, ns, b.q, r.obs@) && calm(b, v2) && reach(b, v2) && settled(b.f, v2, p.ch, Cfg { mem: m2, ..p.c })
    }),
{
    hide(lmem);
    hide(all_past);
    hide(holds);
    let m2 = put_bytes(v.mem, id, d, bs);
    let v2 = Vw { mem: m2, ..v };
    let s = virt(cx_of(b, v), n0, b.q, st.log@);
    lemma_new_put(v.mem, id, d, bs);
    lemma_new(p.ch.nu, v.mem, m2);
    crate::ef_told::lemma_own_new(v2, p.ch.nu, ns, b.q, r.obs@);
    let t = virt(cx_of(b, v), ns, b.q, r.log@);
    assert(twins(v2.kn, m2, t.mem)) by {
        assert forall|y: u64| s.mem.dom().contains(y) && #[trigger] t.mem[y] != s.mem[y] implies s.wr.contains(y) by { lemma_seen_wr(v.kn, v.mem, v.l, s, id, y); }
        crate::ef_told::lemma_twins(v.kn, v.mem, v.l, s, m2, t);
    }
    assert forall|k: nat| #[trigger] is_block(m2, v.l, k) == is_block(v.mem, v.l, k) by {}
    thm_laid(v.mem, v.l, b.f, locs_of(p.c.stk), m2, v.l);
    assert forall|k: nat| #[trigger] seen(m2, v.l, k) == seen(v.mem, v.l, k) by {}
    crate::ef_seg::lemma_lows_same(b.low, v.mem, m2);
    crate::ef_seg::lemma_lows_trans(b.low, b.mem0, v.mem, m2);
    assert(calm(b, v2)) by { crate::ef_place::lemma_owned_same(v, m2); assert forall|k: nat| #[trigger] b.rest.contains(k) implies k < b.mem0.objs.len() && m2.objs[k as int] == b.mem0.objs[k as int] && private(m2, v.l, k) && !v.ob.contains(k) by { assert(k != id); } }
    assert(reach(b, v2)) by {
        assert forall|k: nat, y: u64| #[trigger] on_obj(m2, v.l, k, y) implies b.q.may.contains((y, false)) && b.q.lv.contains(y) && (m2.objs[k as int].wr ==> b.q.may.contains((y, true))) && (b.lent.contains(y) ==> k >= b.since && b.sees) by { assert(on_obj(v.mem, v.l, k, y)); }
        assert forall|k: nat, a: nat, y: u64| #[trigger] on_copy(v.kn, m2, k, a, y) implies b.q.may.contains((y, false)) && b.q.lv.contains(y) && !b.lent.contains(y) by { assert(on_copy(v.kn, v.mem, k, a, y)); }
    }
    if b.l0.heap {
        let hp = b.kn.recs;
        assert(seen(v.mem, v.l, id));
        assert forall|y: u64| #[trigger] own(b.s0, hp, y as int) implies lmem(ns, b.q, r.log@)[y] == b.s0.mem[y] by {
            lemma_own_eq(b.s0, s, hp, y as int);
            if x <= y < x + n {
                crate::ef_leaf::lemma_extent(v.kn, v.mem, v.l, s, id);
                crate::ef_leaf::lemma_seen_tight(v.kn, v.mem, v.l, s, id, y as int);
            }
        }
    }
}

} // verus!
