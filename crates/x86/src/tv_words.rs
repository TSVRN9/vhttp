//! A stretch of memory in words (docs/x86/design.md §8): what is at an address that a term gives, read and written as the machine state knows it; `n`
//! bytes read as a list of words, a byte that the state knows nothing of as a variable of its own; and such a list written elsewhere.
use crate::abi::Layout;
#[cfg(verus_keep_ghost)]
use crate::mem_cpy::{lemma_store, top};
#[cfg(verus_keep_ghost)]
use crate::mem_run::lemma_part;
#[cfg(verus_keep_ghost)]
use crate::mem_set::{fill, lemma_fill8};
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::*;
#[cfg(verus_keep_ghost)]
use crate::tv_cut::lemma_facts_ext;
use crate::tv_log::log_read;
use crate::tv_mem::*;
#[cfg(verus_keep_ghost)]
use crate::tv_same::*;
use crate::tv_step_base::*;
use crate::tv_step_opnd::*;
use crate::tv_step_rg::*;
use crate::tv_step_ro::sym_rom;
use crate::tv_step_wr::*;
use crate::tv_sym::*;
use crate::tv_term::*;
use vstd::prelude::*;

verus! {

// ---- one word ----

/// The `n` bytes at the term `at` are mapped, and `t` their value.
pub open spec fn read_ok(stk: u64, gs: Seq<Rg>, fs: Seq<Fact>, n0: Seq<Node>, m: MS, at: usize, n: u8, n1: Seq<Node>, t: usize) -> bool {
    forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(n0, q, lay, s0, m, stk, s) && q.gs == gs && facts_ok(n0, q, fs)
        ==> mapped(s, val(n0, q, at), n as nat) && le_bytes(s.mem, val(n0, q, at), n as nat) == val(n1, q, t)
}

#[verifier::spinoff_prover]
pub fn read_at(a: &mut Arena, stk: u64, gs: &Vec<Rg>, fs: &Vec<Fact>, m: &MS, at: usize, n: u8) -> (r: Option<usize>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *m), facts_in(old(a).ns@, fs@), old(a).has(at), n_ok(n),
    ensures final(a).wf(), ext(*old(a), *final(a)), r matches Some(t) ==> final(a).has(t) && read_ok(stk, gs@, fs@, old(a).ns@, *m, at, n, final(a).ns@, t),
{
    hide(mrel);
    hide(mem_rel);
    hide(mapped);
    hide(le_bytes);
    hide(mem_now);
    hide(off_own);
    let ghost a0 = *a;
    let c = resolve(a, at);
    if let (Some(c), false) = (c, c.is_some() && at_hole(&m.hs, c.unwrap())) {
        let r = sym_load(a, stk, m, c, n);
        proof {
            if let Some(t) = r {
                assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(a0.ns@, q, lay, s0, *m, stk, s) && q.gs == gs@ && facts_ok(a0.ns@, q, fs@)
                    implies mapped(s, val(a0.ns@, q, at), n as nat) && le_bytes(s.mem, val(a0.ns@, q, at), n as nat) == val(a.ns@, q, t) by {
                    lemma_rel_facts(a0.ns@, q, lay, s0, *m, stk, s);
                }
            }
        }
        return r;
    }
    let rom = sym_rom(a, gs, fs, at, n);
    let ghost a1 = *a;
    if rom.is_some() {
        proof {
            let t = rom->Some_0;
            assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(a0.ns@, q, lay, s0, *m, stk, s) && q.gs == gs@ && facts_ok(a0.ns@, q, fs@)
                implies mapped(s, val(a0.ns@, q, at), n as nat) && le_bytes(s.mem, val(a0.ns@, q, at), n as nat) == val(a.ns@, q, t) by {
                lemma_rel_facts(a0.ns@, q, lay, s0, *m, stk, s);
                assert(same_off(q.gs, q.may, lay, s0, s.mem)) by { reveal(mem_now); }
            }
        }
        return rom;
    }
    proof { lemma_ext(a0, a1); lemma_facts_ext(a0, a1, fs@); lemma_lmem_ext(a0, a1, rho0(), m.log@); }
    let ad = crate::tv_step_rg::by_facts(a, gs, fs, at, n);
    let ghost a2 = *a;
    proof { lemma_ext_trans(a0, a1, a2); lemma_facts_ext(a1, a2, fs@); lemma_lmem_ext(a0, a2, rho0(), m.log@); }
    let ad = ad?;
    let t = match log_read(a, gs, fs, &m.log, ad, n) { Some(t) => t, None => { proof { lemma_ext_trans(a0, a2, *a); } return None } };
    proof {
        lemma_ext_trans(a0, a2, *a);
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(a0.ns@, q, lay, s0, *m, stk, s) && q.gs == gs@ && facts_ok(a0.ns@, q, fs@)
            implies mapped(s, val(a0.ns@, q, at), n as nat) && le_bytes(s.mem, val(a0.ns@, q, at), n as nat) == val(a.ns@, q, t) by {
            lemma_rel_facts(a0.ns@, q, lay, s0, *m, stk, s);
            let v = val(a0.ns@, q, at);
            assert(val(a1.ns@, q, at) == v && facts_ok(a1.ns@, q, fs@) && facts_ok(a2.ns@, q, fs@));
            assert(val(a2.ns@, q, ad) == v);
            assert(pin(q, lay, s0)) by { reveal(mrel); }
            assert(off_own(q.may, lay, s, v, n));
            lemma_off_read(a0.ns@, q, lay, s0, m.log@, s, v, n);
            lemma_lmem_ext(a0, a2, q, m.log@);
            assert(mapped(s, v, n as nat)) by { reveal(off_own); }
        }
    }
    Some(t)
}

pub open spec fn put_mem(s: MState, a: u64, n: nat, v: nat) -> MState { MState { mem: put_bytes(s.mem, a, n, v), ..s } }

/// `m1` describes what `m0` does with the `n` low bytes of `t` written at the term `at`.
pub open spec fn write_ok(stk: u64, gs: Seq<Rg>, fs: Seq<Fact>, n0: Seq<Node>, m0: MS, at: usize, n: u8, t: usize, n1: Seq<Node>, m1: MS) -> bool {
    forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(n0, q, lay, s0, m0, stk, s) && q.gs == gs && facts_ok(n0, q, fs)
        ==> writable(s, val(n0, q, at), n as nat) && rel(n1, q, lay, s0, m1, stk, put_mem(s, val(n0, q, at), n as nat, val(n0, q, t) as nat))
}

#[verifier::spinoff_prover]
pub fn write_at(a: &mut Arena, stk: u64, gs: &Vec<Rg>, fs: &Vec<Fact>, m: &mut MS, at: usize, n: u8, t: usize) -> (r: bool)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), facts_in(old(a).ns@, fs@), old(a).has(at), old(a).has(t), n_ok(n),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r ==> ms_in(final(a).ns@, stk, *final(m)) && final(m).g == old(m).g && final(m).fl == old(m).fl && final(m).pc == old(m).pc && write_ok(stk, gs@, fs@, old(a).ns@, *old(m), at, n, t, final(a).ns@, *final(m)),
{
    hide(mrel);
    hide(put_bytes);
    hide(in_x);
    hide(inside);
    let ghost (a0, m0) = (*a, *m);
    let c = resolve(a, at);
    if let (Some(c), false) = (c, c.is_some() && at_hole(&m.hs, c.unwrap())) {
        let r = sym_store(a, stk, m, c, n, t);
        proof {
            if r {
                assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(a0.ns@, q, lay, s0, m0, stk, s) && q.gs == gs@ && facts_ok(a0.ns@, q, fs@)
                    implies writable(s, val(a0.ns@, q, at), n as nat) && rel(a.ns@, q, lay, s0, *m, stk, put_mem(s, val(a0.ns@, q, at), n as nat, val(a0.ns@, q, t) as nat)) by {
                    lemma_rel_facts(a0.ns@, q, lay, s0, m0, stk, s);
                    let _ = put_bytes(s.mem, wrap(lay.rsp + c), n as nat, val(a0.ns@, q, t) as nat);
                }
            }
        }
        return r;
    }
    let ghost ab = *a;
    let ad = crate::tv_step_wr::wr_by_facts(a, gs, fs, at, n);
    proof { lemma_ext_trans(a0, ab, *a); lemma_facts_ext(a0, *a, fs@); lemma_rel_ext(a0, *a, stk, m0); }
    let ad = match ad { Some(ad) => ad, None => return false };
    let wr = Wr { at: ad, n, t };
    m.log.push(wr);
    proof {
        assert(ms_in(a.ns@, stk, *m)) by {
            assert forall|j: int| 0 <= j < m.log@.len() implies wr_in(a.ns@, #[trigger] m.log@[j]) by { if j < m0.log@.len() { assert(m.log@[j] == m0.log@[j]); } }
        }
        assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(a0.ns@, q, lay, s0, m0, stk, s) && q.gs == gs@ && facts_ok(a0.ns@, q, fs@)
            implies writable(s, val(a0.ns@, q, at), n as nat) && rel(a.ns@, q, lay, s0, *m, stk, put_mem(s, val(a0.ns@, q, at), n as nat, val(a0.ns@, q, t) as nat)) by {
            lemma_rel_facts(a0.ns@, q, lay, s0, m0, stk, s);
            assert(facts_ok(a.ns@, q, fs@) && val(a.ns@, q, ad) == val(a0.ns@, q, at)) by { assert(facts_ok(ab.ns@, q, fs@)); }
            assert(pin(q, lay, s0)) by { reveal(mrel); }
            lemma_ext_val(a0, *a, q, t);
            assert(rel(a.ns@, q, lay, s0, m0, stk, s));
            assert(in_x(q, q.gs, s0, val(a.ns@, q, ad), n));
            lemma_wr_rel(a.ns@, q, lay, s0, m0, *m, stk, s, wr);
        }
    }
    true
}

// ---- a list of words ----

/// `n` bytes at offset `o`: the term `t`, or, of a single byte, nothing.
#[derive(Clone, Copy)]
pub struct Ch { pub o: u64, pub n: u8, pub t: Option<usize> }

/// The words of `cs` are the first `k` bytes, in order.
pub open spec fn tiles(cs: Seq<Ch>, k: int) -> bool
    decreases cs.len(),
{
    if cs.len() == 0 { k == 0 } else { let c = cs.last(); n_ok(c.n) && c.o + c.n == k && tiles(cs.drop_last(), c.o as int) }
}

pub proof fn lemma_tiles_push(cs: Seq<Ch>, k: int, c: Ch)
    requires tiles(cs, k), c.o == k, n_ok(c.n),
    ensures tiles(cs.push(c), k + c.n),
{
    assert(cs.push(c).drop_last() =~= cs);
}

/// Offset `o` from the term `p`.
pub open spec fn far_by(q: Rho, n0: Seq<Node>, p: usize, o: u64, n1: Seq<Node>, at: usize) -> bool { val(n1, q, at) == wrap(val(n0, q, p) + o) }

pub fn offset(a: &mut Arena, p: usize, o: u64) -> (r: usize)
    requires old(a).wf(), old(a).has(p),
    ensures grew(*old(a), *final(a), r), forall|q: Rho| #[trigger] val(final(a).ns@, q, r) == wrap(val(old(a).ns@, q, p) + o),
{
    if o == 0 {
        proof { lemma_ext(*a, *a); assert forall|q: Rho| #[trigger] val(a.ns@, q, p) == wrap(val(a.ns@, q, p) + o) by { lemma_wrap_id(val(a.ns@, q, p)); } }
        return p;
    }
    bin_c(a, Op::Add, p, o, FUEL)
}

/// The word `c` of what is at `b` in `src`.
pub open spec fn ch_is(ns: Seq<Node>, q: Rho, src: Map<u64, u8>, b: u64, c: Ch) -> bool { c.t matches Some(t) && le_bytes(src, wrap(b + c.o), c.n as nat) == val(ns, q, t) }

/// Every word of `cs` that is known is what is at the term `p` in memory; the others are bytes.
pub open spec fn read_all(stk: u64, gs: Seq<Rg>, fs: Seq<Fact>, n0: Seq<Node>, m: MS, p: usize, n1: Seq<Node>, cs: Seq<Ch>) -> bool {
    forall|i: int| 0 <= i < cs.len() ==> (match (#[trigger] cs[i]).t { None => cs[i].n == 1, Some(t) => t < n1.len() })
        && forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(n0, q, lay, s0, m, stk, s) && q.gs == gs && facts_ok(n0, q, fs) && cs[i].t is Some ==> ch_is(n1, q, s.mem, val(n0, q, p), cs[i])
}

proof fn lemma_read_all_ext(stk: u64, gs: Seq<Rg>, fs: Seq<Fact>, n0: Seq<Node>, m: MS, p: usize, a: Arena, b: Arena, cs: Seq<Ch>)
    requires read_all(stk, gs, fs, n0, m, p, a.ns@, cs), ext(a, b),
    ensures read_all(stk, gs, fs, n0, m, p, b.ns@, cs),
{
    hide(rel);
    hide(le_bytes);
    assert forall|i: int| 0 <= i < cs.len() implies (match (#[trigger] cs[i]).t { None => cs[i].n == 1, Some(t) => t < b.ns@.len() })
        && forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(n0, q, lay, s0, m, stk, s) && q.gs == gs && facts_ok(n0, q, fs) && cs[i].t is Some ==> ch_is(b.ns@, q, s.mem, val(n0, q, p), cs[i]) by {
        if let Some(t) = cs[i].t {
            assert(a.has(t));
            assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(n0, q, lay, s0, m, stk, s) && q.gs == gs && facts_ok(n0, q, fs) implies ch_is(b.ns@, q, s.mem, val(n0, q, p), cs[i]) by {
                assert(ch_is(a.ns@, q, s.mem, val(n0, q, p), cs[i]));
                lemma_ext_val(a, b, q, t);
            }
        }
    }
}

/// The widest word at `p + o` that the state knows, of at most `z` bytes.
#[verifier::spinoff_prover]
fn word(a: &mut Arena, stk: u64, gs: &Vec<Rg>, fs: &Vec<Fact>, m: &MS, p: usize, o: u64, z: u64) -> (r: Ch)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *m), facts_in(old(a).ns@, fs@), old(a).has(p), z >= 1,
    ensures
        final(a).wf(), ext(*old(a), *final(a)), r.o == o, n_ok(r.n), r.n <= z, r.t is None ==> r.n == 1, r.t matches Some(t) ==> final(a).has(t),
        r.t is Some ==> forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(old(a).ns@, q, lay, s0, *m, stk, s) && q.gs == gs@ && facts_ok(old(a).ns@, q, fs@)
            ==> ch_is(final(a).ns@, q, s.mem, val(old(a).ns@, q, p), r),
{
    hide(rel);
    hide(le_bytes);
    hide(mapped);
    let ghost a0 = *a;
    let at = offset(a, p, o);
    let mut n: u8 = 8;
    loop
        invariant
            a0 == *old(a), a0.wf(), a.wf(), ext(a0, *a), a0.has(p), a.has(at), ms_in(a0.ns@, stk, *m), facts_in(a0.ns@, fs@), n_ok(n), z >= 1,
            forall|q: Rho| #[trigger] val(a.ns@, q, at) == wrap(val(a0.ns@, q, p) + o),
        decreases n,
    {
        if n as u64 <= z {
            let ghost a1 = *a;
            proof { lemma_rel_ext(a0, a1, stk, *m); lemma_facts_ext(a0, a1, fs@); }
            let r = read_at(a, stk, gs, fs, m, at, n);
            proof { lemma_ext_trans(a0, a1, *a); lemma_ext(a1, *a); }
            if let Some(t) = r {
                proof {
                    assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(a0.ns@, q, lay, s0, *m, stk, s) && q.gs == gs@ && facts_ok(a0.ns@, q, fs@)
                        implies ch_is(a.ns@, q, s.mem, val(a0.ns@, q, p), Ch { o, n, t: Some(t) }) by { assert(rel(a1.ns@, q, lay, s0, *m, stk, s)); }
                }
                return Ch { o, n, t: Some(t) };
            }
        }
        if n == 1 { return Ch { o, n: 1, t: None }; }
        n = n / 2;
    }
}

/// The `z` bytes at the term `p`.
#[verifier::spinoff_prover]
pub fn words(a: &mut Arena, stk: u64, gs: &Vec<Rg>, fs: &Vec<Fact>, m: &MS, p: usize, z: u64) -> (r: Vec<Ch>)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *m), facts_in(old(a).ns@, fs@), old(a).has(p),
    ensures final(a).wf(), ext(*old(a), *final(a)), tiles(r@, z as int), read_all(stk, gs@, fs@, old(a).ns@, *m, p, final(a).ns@, r@),
{
    hide(rel);
    let ghost a0 = *a;
    let mut cs: Vec<Ch> = Vec::new();
    let mut o: u64 = 0;
    proof { lemma_ext(a0, a0); }
    while o < z
        invariant
            o <= z, a0.wf(), a.wf(), ext(a0, *a), a0.has(p), ms_in(a0.ns@, stk, *m), facts_in(a0.ns@, fs@), tiles(cs@, o as int),
            read_all(stk, gs@, fs@, a0.ns@, *m, p, a.ns@, cs@),
        decreases z - o,
    {
        let ghost a1 = *a;
        let ghost cs0 = cs@;
        proof { lemma_rel_ext(a0, a1, stk, *m); lemma_facts_ext(a0, a1, fs@); }
        let c = word(a, stk, gs, fs, m, p, o, z - o);
        proof {
            lemma_ext_trans(a0, a1, *a);
            lemma_ext_val(a0, a1, rho0(), p);
            lemma_read_all_ext(stk, gs@, fs@, a0.ns@, *m, p, a1, *a, cs0);
            lemma_tiles_push(cs0, o as int, c);
        }
        cs.push(c);
        proof {
            assert forall|i: int| 0 <= i < cs@.len() implies (match (#[trigger] cs@[i]).t { None => cs@[i].n == 1, Some(t) => t < a.ns@.len() })
                && forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(a0.ns@, q, lay, s0, *m, stk, s) && q.gs == gs@ && facts_ok(a0.ns@, q, fs@) && cs@[i].t is Some ==> ch_is(a.ns@, q, s.mem, val(a0.ns@, q, p), cs@[i]) by {
                if i < cs0.len() { assert(cs@[i] == cs0[i]); } else {
                    assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(a0.ns@, q, lay, s0, *m, stk, s) && q.gs == gs@ && facts_ok(a0.ns@, q, fs@) && c.t is Some implies ch_is(a.ns@, q, s.mem, val(a0.ns@, q, p), c) by {
                        assert(rel(a1.ns@, q, lay, s0, *m, stk, s));
                        lemma_ext_val(a0, a1, q, p);
                    }
                }
            }
        }
        o = o + c.n as u64;
    }
    cs
}

// ---- the bytes nothing is known of ----

/// From the variable `u` on `q` has the `z` bytes at `b` in `src`, one each.
pub open spec fn has_bytes(q: Rho, u: int, src: Map<u64, u8>, b: u64, z: int) -> bool {
    q.vars.len() >= u + z && forall|i: int| 0 <= i < z ==> q.vars[u + i] == (#[trigger] src[wrap(b + i)]) as u64
}

pub open spec fn all_known(ns: Seq<Node>, cs: Seq<Ch>) -> bool { forall|i: int| 0 <= i < cs.len() ==> ((#[trigger] cs[i]).t matches Some(t) && t < ns.len()) }

/// `ds` is `cs` with byte `o`, if unknown, the variable `u + o`.
pub open spec fn named(cs: Seq<Ch>, u: usize, n1: Seq<Node>, ds: Seq<Ch>) -> bool {
    ds.len() == cs.len() && forall|i: int| 0 <= i < cs.len() ==> (#[trigger] ds[i]).o == cs[i].o && ds[i].n == cs[i].n && match cs[i].t {
        Some(t) => ds[i].t == Some(t),
        None => ds[i].t matches Some(t) && t < n1.len() && n1[t as int] == Node::Var((u + cs[i].o) as usize),
    }
}

pub proof fn lemma_tiles_same(cs: Seq<Ch>, ds: Seq<Ch>, k: int)
    requires tiles(cs, k), ds.len() == cs.len(), forall|i: int| 0 <= i < cs.len() ==> (#[trigger] ds[i]).o == cs[i].o && ds[i].n == cs[i].n,
    ensures tiles(ds, k), forall|i: int| 0 <= i < ds.len() ==> n_ok((#[trigger] ds[i]).n) && ds[i].o + ds[i].n <= k,
    decreases cs.len(),
{
    if cs.len() > 0 {
        let (c, d) = (cs.drop_last(), ds.drop_last());
        assert(ds[ds.len() - 1].o == cs.last().o);
        assert forall|i: int| 0 <= i < c.len() implies (#[trigger] d[i]).o == c[i].o && d[i].n == c[i].n by { assert(ds[i].o == cs[i].o); }
        lemma_tiles_same(c, d, cs.last().o as int);
        assert forall|i: int| 0 <= i < ds.len() implies n_ok((#[trigger] ds[i]).n) && ds[i].o + ds[i].n <= k by { if i < d.len() { assert(d[i] == ds[i]); } }
    }
}

pub fn name(a: &mut Arena, cs: &Vec<Ch>, u: usize, Ghost(z): Ghost<int>) -> (r: Vec<Ch>)
    requires old(a).wf(), tiles(cs@, z), u + z <= usize::MAX,
    ensures final(a).wf(), ext(*old(a), *final(a)), named(cs@, u, final(a).ns@, r@), tiles(r@, z),
{
    let ghost a0 = *a;
    proof { lemma_ext(a0, a0); lemma_tiles_same(cs@, cs@, z); }
    let mut ds: Vec<Ch> = Vec::new();
    let mut i: usize = 0;
    while i < cs.len()
        invariant
            i <= cs@.len(), ds@.len() == i, a.wf(), ext(a0, *a), u + z <= usize::MAX, forall|i: int| 0 <= i < cs@.len() ==> n_ok((#[trigger] cs@[i]).n) && cs@[i].o + cs@[i].n <= z,
            named(cs@.take(i as int), u, a.ns@, ds@),
        decreases cs@.len() - i,
    {
        let c = cs[i];
        let ghost (a1, d0) = (*a, ds@);
        let t = match c.t { Some(t) => { proof { lemma_ext(a1, a1); } t }, None => { proof { assert(cs@[i as int] == c); } intern(a, Node::Var(u + c.o as usize)) } };
        ds.push(Ch { o: c.o, n: c.n, t: Some(t) });
        proof {
            lemma_ext_trans(a0, a1, *a);
            let (c1, c0) = (cs@.take(i + 1), cs@.take(i as int));
            assert forall|j: int| 0 <= j < c1.len() implies (#[trigger] ds@[j]).o == c1[j].o && ds@[j].n == c1[j].n && match c1[j].t {
                Some(t) => ds@[j].t == Some(t),
                None => ds@[j].t matches Some(t) && t < a.ns@.len() && a.ns@[t as int] == Node::Var((u + c1[j].o) as usize),
            } by { if j < i { assert(ds@[j] == d0[j] && c1[j] == c0[j]); if c0[j].t is None { let t = d0[j].t->Some_0; assert(a1.ns@[t as int] == a.ns@[t as int]); } } }
        }
        i += 1;
    }
    proof { assert(cs@.take(i as int) =~= cs@); lemma_tiles_same(cs@, ds@, z); }
    ds
}

/// Every word is known, under a valuation that has the unknown bytes.
#[verifier::spinoff_prover]
pub proof fn lemma_named(stk: u64, gs: Seq<Rg>, fs: Seq<Fact>, a0: Arena, m: MS, p: usize, a1: Arena, cs: Seq<Ch>, u: usize, a2: Arena, ds: Seq<Ch>, z: int, q: Rho, q2: Rho, lay: Layout, s0: MState, s: MState)
    requires
        ext(a0, a1), ext(a1, a2), tiles(cs, z), read_all(stk, gs, fs, a0.ns@, m, p, a1.ns@, cs), named(cs, u, a2.ns@, ds), u + z <= usize::MAX,
        rel(a0.ns@, q, lay, s0, m, stk, s), q.gs == gs, facts_ok(a0.ns@, q, fs), same(a1.ns@, q, q2), has_bytes(q2, u as int, s.mem, val(a0.ns@, q, p), z),
    ensures all_known(a2.ns@, ds), forall|i: int| 0 <= i < ds.len() ==> ch_is(a2.ns@, q2, s.mem, val(a0.ns@, q, p), #[trigger] ds[i]),
{
    hide(rel);
    hide(same);
    lemma_tiles_same(cs, cs, z);
    let b = val(a0.ns@, q, p);
    assert forall|i: int| 0 <= i < ds.len() implies ((#[trigger] ds[i]).t matches Some(t) && t < a2.ns@.len()) && ch_is(a2.ns@, q2, s.mem, b, ds[i]) by {
        let c = cs[i];
        match c.t {
            Some(t) => { assert(ch_is(a1.ns@, q, s.mem, b, c)); lemma_same_val(a1.ns@, q, q2, t); lemma_ext_val(a1, a2, q2, t); },
            None => {
                let t = ds[i].t->Some_0;
                assert(c.o + c.n <= z && c.n == 1);
                assert(q2.vars[u + c.o] == src_byte(s.mem, b, c.o as int));
                assert(val(a2.ns@, q2, t) == q2.vars[u + c.o]);
                assert(le_bytes(s.mem, wrap(b + c.o), 1) == s.mem[wrap(b + c.o)] as nat) by { reveal_with_fuel(le_bytes, 2); }
            },
        }
    }
}

pub open spec fn src_byte(m: Map<u64, u8>, b: u64, i: int) -> u64 { m[wrap(b + i)] as u64 }

// ---- a list of one byte ----

/// Memory that has the byte `x` everywhere.
pub open spec fn flat(x: u8) -> Map<u64, u8> { Map::new(Set::range(0u64, u64::MAX).insert(u64::MAX), |a: u64| x) }

proof fn lemma_flat(x: u8, a: u64, n: nat)
    ensures le_bytes(flat(x), a, n) == fill(x as nat, n),
    decreases n,
{
    if n > 0 { lemma_flat(x, wrap(a + 1), (n - 1) as nat); assert(flat(x)[a] == x); }
}

fn fill_x(x: u64, n: u8) -> (r: u64)
    requires x < 0x100, n_ok(n),
    ensures r == fill(x as nat, n as nat),
{
    proof { reveal_with_fuel(fill, 9); }
    if n == 8 { x * 0x0101_0101_0101_0101 } else if n == 4 { x * 0x0101_0101 } else if n == 2 { x * 0x0101 } else { x }
}

/// `z` bytes `x`.
#[verifier::spinoff_prover]
pub fn fills(a: &mut Arena, x: u64, z: u64) -> (r: Vec<Ch>)
    requires old(a).wf(), x < 0x100,
    ensures final(a).wf(), ext(*old(a), *final(a)), tiles(r@, z as int), all_known(final(a).ns@, r@), forall|q: Rho, i: int| 0 <= i < r@.len() ==> #[trigger] ch_is(final(a).ns@, q, flat(x as u8), 0, r@[i]),
{
    hide(le_bytes);
    let ghost a0 = *a;
    let mut cs: Vec<Ch> = Vec::new();
    let mut o: u64 = 0;
    proof { lemma_ext(a0, a0); }
    while o < z
        invariant
            o <= z, a.wf(), ext(a0, *a), x < 0x100, tiles(cs@, o as int), all_known(a.ns@, cs@), forall|q: Rho, i: int| 0 <= i < cs@.len() ==> #[trigger] ch_is(a.ns@, q, flat(x as u8), 0, cs@[i]),
        decreases z - o,
    {
        let ghost (a1, c0) = (*a, cs@);
        let n: u8 = if z - o >= 8 { 8 } else if z - o >= 4 { 4 } else if z - o >= 2 { 2 } else { 1 };
        let t = konst(a, fill_x(x, n));
        let c = Ch { o, n, t: Some(t) };
        cs.push(c);
        proof {
            lemma_ext_trans(a0, a1, *a);
            lemma_tiles_push(c0, o as int, c);
            assert forall|i: int| 0 <= i < cs@.len() implies ((#[trigger] cs@[i]).t matches Some(t) && t < a.ns@.len()) by { if i < c0.len() { assert(cs@[i] == c0[i]); } }
            assert forall|q: Rho, i: int| 0 <= i < cs@.len() implies #[trigger] ch_is(a.ns@, q, flat(x as u8), 0, cs@[i]) by {
                if i < c0.len() { assert(ch_is(a1.ns@, q, flat(x as u8), 0, c0[i])); lemma_ext_val(a1, *a, q, c0[i].t->Some_0); } else { lemma_flat(x as u8, wrap(0 + o), n as nat); }
            }
        }
        o = o + n as u64;
    }
    cs
}

// ---- the list written ----

/// `s` with the words of `cs` written at `d`.
pub open spec fn puts(ns: Seq<Node>, q: Rho, d: u64, cs: Seq<Ch>, s: MState) -> MState
    decreases cs.len(),
{
    if cs.len() == 0 { s } else { let c = cs.last(); put_mem(puts(ns, q, d, cs.drop_last(), s), wrap(d + c.o), c.n as nat, val(ns, q, c.t->Some_0) as nat) }
}

/// It is the bytes at `b` in `src`, at `d`.
pub proof fn lemma_puts(ns: Seq<Node>, q: Rho, d: u64, cs: Seq<Ch>, s: MState, src: Map<u64, u8>, b: u64, k: int)
    requires tiles(cs, k), d + k <= top(), b + k <= top(), forall|i: int| 0 <= i < cs.len() ==> ch_is(ns, q, src, b, #[trigger] cs[i]),
    ensures
        ({ let r = puts(ns, q, d, cs, s); r == (MState { mem: r.mem, ..s }) }),
        forall|x: u64| #[trigger] puts(ns, q, d, cs, s).mem[x] == if d <= x < d + k { src[(b + (x - d)) as u64] } else { s.mem[x] },
    decreases cs.len(),
{
    hide(le_bytes);
    hide(put_bytes);
    if cs.len() > 0 {
        let (c, c0) = (cs.last(), cs.drop_last());
        assert forall|i: int| 0 <= i < c0.len() implies ch_is(ns, q, src, b, #[trigger] c0[i]) by { assert(c0[i] == cs[i]); }
        lemma_puts(ns, q, d, c0, s, src, b, c.o as int);
        let (r0, r) = (puts(ns, q, d, c0, s), puts(ns, q, d, cs, s));
        assert(ch_is(ns, q, src, b, cs[cs.len() - 1]));
        lemma_wrap_id((d + c.o) as u64);
        lemma_wrap_id((b + c.o) as u64);
        let (d1, b1) = ((d + c.o) as u64, (b + c.o) as u64);
        lemma_store(r0.mem, src, d1, b1, c.n as nat);
        assert(r.mem == put_bytes(r0.mem, d1, c.n as nat, le_bytes(src, b1, c.n as nat)));
    }
}

#[verifier::spinoff_prover]
pub fn write_all(a: &mut Arena, stk: u64, gs: &Vec<Rg>, fs: &Vec<Fact>, m: &mut MS, p: usize, cs: &Vec<Ch>, Ghost(k): Ghost<int>) -> (r: bool)
    requires old(a).wf(), ms_in(old(a).ns@, stk, *old(m)), facts_in(old(a).ns@, fs@), old(a).has(p), all_known(old(a).ns@, cs@), tiles(cs@, k),
    ensures
        final(a).wf(), ext(*old(a), *final(a)),
        r ==> ms_in(final(a).ns@, stk, *final(m)) && final(m).g@ == old(m).g@ && final(m).pc == old(m).pc
            && forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(old(a).ns@, q, lay, s0, *old(m), stk, s) && q.gs == gs@ && facts_ok(old(a).ns@, q, fs@)
                ==> rel(final(a).ns@, q, lay, s0, *final(m), stk, puts(old(a).ns@, q, val(old(a).ns@, q, p), cs@, s)),
{
    hide(rel);
    hide(ms_in);
    let ghost (a0, m0) = (*a, *m);
    proof { lemma_ext(a0, a0); lemma_tiles_same(cs@, cs@, k); }
    let mut i: usize = 0;
    while i < cs.len()
        invariant
            a0 == *old(a), i <= cs@.len(), a0.wf(), a.wf(), ext(a0, *a), a0.has(p), facts_in(a0.ns@, fs@), ms_in(a.ns@, stk, *m), m.g@ == m0.g@, m.pc == m0.pc,
            all_known(a0.ns@, cs@), forall|i: int| 0 <= i < cs@.len() ==> n_ok((#[trigger] cs@[i]).n) && cs@[i].o + cs@[i].n <= k,
            forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(a0.ns@, q, lay, s0, m0, stk, s) && q.gs == gs@ && facts_ok(a0.ns@, q, fs@)
                ==> rel(a.ns@, q, lay, s0, *m, stk, puts(a0.ns@, q, val(a0.ns@, q, p), cs@.take(i as int), s)),
        decreases cs@.len() - i,
    {
        let c = cs[i];
        let ghost (a1, m1) = (*a, *m);
        proof { assert(cs@[i as int] == c); lemma_ext(a0, a1); }
        let t = match c.t { Some(t) => t, None => return false };
        let at = offset(a, p, c.o);
        let ghost a2 = *a;
        proof { lemma_ext_trans(a0, a1, a2); lemma_rel_ext(a1, a2, stk, m1); lemma_facts_ext(a0, a2, fs@); lemma_ext(a0, a2); }
        if !write_at(a, stk, gs, fs, m, at, c.n, t) { proof { lemma_ext_trans(a0, a2, *a); } return false; }
        proof {
            lemma_ext_trans(a0, a2, *a);
            assert forall|q: Rho, lay: Layout, s0: MState, s: MState| #[trigger] rel(a0.ns@, q, lay, s0, m0, stk, s) && q.gs == gs@ && facts_ok(a0.ns@, q, fs@)
                implies rel(a.ns@, q, lay, s0, *m, stk, puts(a0.ns@, q, val(a0.ns@, q, p), cs@.take(i + 1), s)) by {
                let d = val(a0.ns@, q, p);
                let r = puts(a0.ns@, q, d, cs@.take(i as int), s);
                assert(cs@.take(i + 1).drop_last() =~= cs@.take(i as int));
                assert(rel(a2.ns@, q, lay, s0, m1, stk, r));
                lemma_ext_val(a0, a1, q, p);
                lemma_ext_val(a0, a2, q, t);
                assert(val(a2.ns@, q, at) == wrap(d + c.o));
            }
        }
        i += 1;
    }
    proof { assert(cs@.take(i as int) =~= cs@); assert forall|q: Rho, s: MState| #![auto] puts(a0.ns@, q, val(a0.ns@, q, p), cs@.take(0), s) == s by {} }
    true
}

} // verus!
