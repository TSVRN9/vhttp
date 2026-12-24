//! **The number of a typed read is settled** (docs/x86/bytes.md §2): a read of pointers' bytes at a type that keeps no provenance takes a number that MIR leaves open (`EEnv::num`).
//! Here it gets the bytes that the machine has there, unless an earlier read at the same place in the same memory settled it, and then it has these bytes already.
#[cfg(verus_keep_ghost)]
use crate::ef_go::{agrees, spot, Nums};
#[cfg(verus_keep_ghost)]
use crate::ef_load::shows;
#[cfg(verus_keep_ghost)]
use crate::ef_mem::private;
#[cfg(verus_keep_ghost)]
use crate::ef_own::{lemma_chosen, shows_own};
#[cfg(verus_keep_ghost)]
use crate::ef_seg::*;
use crate::ef_sim::{Ch, Pt, Side};
#[cfg(verus_keep_ghost)]
use crate::ef_sim::{ch_le, lemma_ch_refl};
use crate::ef_state::*;
use crate::ef_val::*;
#[cfg(verus_keep_ghost)]
use crate::ef_way::under;
#[cfg(verus_keep_ghost)]
use crate::eff_abi::{frozen, mem_rep, ptr_rep, seen};
#[cfg(verus_keep_ghost)]
use crate::state::wrap;
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::tv_mem::lmem;
use crate::tv_term::*;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::target;
use ctmir::sem_eff::{EEnv, Mem, Obj, Prov, PV};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::has_prov;
use vstd::prelude::*;

verus! {

pub open spec fn bytes_at(mm: Map<u64, u8>, a: nat, n: nat) -> Seq<u8> { Seq::new(n, |i: int| mm[wrap(a + i)]) }

/// `ch` with the number `h` for a read at `p` in `mem`, if it has none.
pub open spec fn with_num(ch: Ch, mem: Mem, p: PV, h: Seq<u8>) -> Ch { if ch.nu.contains_key((mem, p)) { ch } else { Ch { nu: ch.nu.insert((mem, p), h), ..ch } } }

/// Every environment that agrees with the choices has the number that they settle.
pub proof fn lemma_num_is(w: Side, ch: Ch, mem: Mem, p: PV)
    requires ch.nu.contains_key((mem, p)),
    ensures forall|e: EEnv| #[trigger] under(w, e, ch) ==> (e.num matches Some(f) && f(mem, p) == ch.nu[(mem, p)]),
{
    assert forall|e: EEnv| #[trigger] under(w, e, ch) implies (e.num matches Some(f) && f(mem, p) == ch.nu[(mem, p)]) by {
        let (c2, f) = choose|c2: Ch, f: Nums| ch_le(ch, c2) && #[trigger] agrees(f, c2) && e == spot(w.fx, c2, f);
        assert(ch.nu.dom().contains((mem, p)) && ch.nu.submap_of(c2.nu));
        assert(c2.nu.dom().contains((mem, p)) && c2.nu[(mem, p)] == ch.nu[(mem, p)]);
        assert(f(mem, p) == c2.nu[(mem, p)]);
    }
}

pub proof fn lemma_with_num(w: Side, ch: Ch, mem: Mem, p: PV, h: Seq<u8>)
    ensures ({
        let c1 = with_num(ch, mem, p, h);
        &&& ch_le(ch, c1) && c1.nu.contains_key((mem, p)) && c1.ob == ch.ob && c1.mp == ch.mp
        &&& forall|e: EEnv| #[trigger] under(w, e, c1) ==> (e.num matches Some(f) && f(mem, p) == c1.nu[(mem, p)])
    }),
{
    lemma_ch_refl(ch);
    lemma_num_is(w, with_num(ch, mem, p, h), mem, p);
}

/// The relation with one number more.
proof fn lemma_mir_num(ns: Seq<Node>, st: SSt, b: Bk, v: Vw, p: Pt, x: PV, h: Seq<u8>)
    requires
        mir_ok(ns, st, b, v, p), target(v.mem, x, 0) matches Some((id, d)) && shows_at(v, id, d, h, lmem(ns, b.q, st.log@))
            && forall|i: int| 0 <= i < st.obs@.len() && #[trigger] v.ob[i] == id && st.obs@[i].live ==> tells(ns, b.q, st.obs@[i].cs@, mask(v.mem.objs[id as int].bytes, h, d, spots_of(b.q, st.obs@)), 0),
    ensures mir_ok(ns, st, b, v, Pt { ch: with_num(p.ch, v.mem, x, h), ..p }),
{
    hide(tells);
    hide(st_ok);
    let (nu, n1) = (p.ch.nu, with_num(p.ch, v.mem, x, h).nu);
    assert(told_own(v, n1, ns, b.q, st.obs@)) by {
        reveal(told_own);
        assert forall|y: PV, i: int| #![trigger n1.contains_key((v.mem, y)), v.ob[i]] n1.contains_key((v.mem, y)) && 0 <= i < st.obs@.len() && st.obs@[i].live
            implies (target(v.mem, y, 0) matches Some((id, d)) ==> (id == v.ob[i] ==> tells(ns, b.q, st.obs@[i].cs@, mask(v.mem.objs[id as int].bytes, n1[(v.mem, y)], d, spots_of(b.q, st.obs@)), 0))) by {
            if nu.contains_key((v.mem, y)) { assert(n1[(v.mem, y)] == nu[(v.mem, y)]); }
        }
    }
    assert(told(v, n1, lmem(ns, b.q, st.log@))) by {
        assert forall|m: Mem, y: PV| #[trigger] n1.contains_key((m, y)) implies crate::ef_past::before(m, v.mem) by { if !nu.contains_key((m, y)) { assert(m == v.mem); } }
        assert forall|y: PV| #[trigger] n1.contains_key((v.mem, y)) implies (target(v.mem, y, 0) matches Some((id, d)) && shows_at(v, id, d, n1[(v.mem, y)], lmem(ns, b.q, st.log@))) by {
            if nu.contains_key((v.mem, y)) { assert(n1[(v.mem, y)] == nu[(v.mem, y)]); }
        }
    }
}

/// Where the machine has the object that the word `a` for `x` points into: its place, or the copy meant.
pub open spec fn base_of(v: Vw, x: PV, a: u64) -> nat {
    let id = target(v.mem, x, 0)->Some_0.0;
    if frozen(v.mem, id) { choose|r: nat| #[trigger] v.kn.copy.contains((id, r)) && a as nat == wrap(r + x.addr - v.mem.objs[id as int].addr) } else { (v.l.at)(id)->Some_0 }
}

/// The machine's bytes from there on, which all copies have.
proof fn lemma_shown_at(v: Vw, x: PV, a: u64, s: MState)
    requires mem_rep(v.kn, v.mem, v.l, s), ptr_rep(v.kn, v.mem, v.l, x, a as nat), target(v.mem, x, 0) is Some, twins(v.kn, v.mem, s.mem),
    ensures ({
        let ((id, d), r) = (target(v.mem, x, 0)->Some_0, base_of(v, x, a));
        &&& (forall|h: Seq<u8>| #[trigger] shown(v.mem.objs[id as int], d, h, s.mem, (r + d) as int) ==> shows_at(v, id, d, h, s.mem)) && (forall|h: Seq<u8>| #[trigger] shows_at(v, id, d, h, s.mem) ==> shown(v.mem.objs[id as int], d, h, s.mem, (r + d) as int)) && a == wrap((r + d) as int) && !private(v.mem, v.l, id)
        &&& if frozen(v.mem, id) { v.kn.copy.contains((id, r)) } else { seen(v.mem, v.l, id) && r == (v.l.at)(id)->Some_0 }
    }),
{
    hide(crate::eff_abi::obj_rep);
    hide(crate::eff_abi::housed);
    let ((id, d), r) = (target(v.mem, x, 0)->Some_0, base_of(v, x, a));
    let (mm, n) = (s.mem, (v.mem.objs[id as int].size - d) as nat);
    let o = v.mem.objs[id as int];
    if frozen(v.mem, id) {
        assert(!seen(v.mem, v.l, id)) by { if (v.l.at)(id) is Some { assert(!frozen(v.mem, id)); } }
        assert forall|h: Seq<u8>| #[trigger] shown(o, d, h, mm, (r + d) as int) implies shows_at(v, id, d, h, mm) by {
            assert forall|c: nat| #[trigger] v.kn.copy.contains((id, c)) implies shown(o, d, h, mm, (c + d) as int) by {
                assert forall|i: int| 0 <= i < n && d + i < o.bytes.len() && has_prov(o.bytes[d + i]) implies #[trigger] h[i] == mm[wrap(c + d + i)] by {
                    assert(h[i] == mm[wrap(r + d + i)]);
                    assert(mm[wrap(r + (d + i))] == mm[wrap(c + (d + i))]);
                }
            }
        }
    } else {
        assert forall|h: Seq<u8>, c: nat| #[trigger] shown(o, d, h, mm, (r + d) as int) && #[trigger] v.kn.copy.contains((id, c)) implies false by { assert(frozen(v.mem, id)); }
    }
}

/// Numbers that show what is at `r + d` are those of a read at the word for it.
proof fn lemma_shows(o: Obj, d: nat, mm: Map<u64, u8>, at: nat, a: u64, g: Seq<u8>, n: nat)
    requires a == wrap(at as int), shown(o, d, g, mm, at as int), d + n <= o.size, o.bytes.len() == o.size,
    ensures forall|i: int| 0 <= i < n && has_prov(o.bytes[d + i]) ==> #[trigger] g[i] == mm[wrap(a + i)],
{
    assert forall|i: int| 0 <= i < n && has_prov(o.bytes[d + i]) implies #[trigger] g[i] == mm[wrap(a + i)] by {
        crate::ef_place::lemma_wraps(at as int, i);
        crate::ef_place::lemma_wraps(a as int, i);
        crate::ef_place::lemma_wrap_id(a);
    }
}

/// **For a read at the machine's word `x`**, `n` bytes: of a seen object or of a copy of a read-only global.
pub proof fn thm_settle_seen(w: Side, ns: Seq<Node>, st: SSt, b: Bk, v: Vw, p: Pt, x: PV, a: u64, n: nat, s: MState) -> (ch1: Ch)
    requires
        mir_ok(ns, st, b, v, p), mem_rep(v.kn, v.mem, v.l, s), obs_ok(v, ns, b.q, st.obs@), ptr_rep(v.kn, v.mem, v.l, x, a as nat), target(v.mem, x, n) is Some,
        s.mem == lmem(ns, b.q, st.log@),
    ensures
        ch_le(p.ch, ch1), mir_ok(ns, st, b, v, Pt { ch: ch1, ..p }), ch1.nu.contains_key((v.mem, x)),
        forall|e: EEnv| #[trigger] under(w, e, ch1) ==> (e.num matches Some(f) && shows(f, v.mem, x, s, a, n)),
{
    hide(mir_ok);
    hide(cks_ok);
    hide(tells);
    hide(shows_at);
    let (id, d) = target(v.mem, x, 0)->Some_0;
    let (mm, r, m) = (s.mem, base_of(v, x, a), (v.mem.objs[id as int].size - d) as nat);
    let h = bytes_at(mm, r + d, m);
    assert(told(v, p.ch.nu, mm)) by { reveal(mir_ok); }
    lemma_shown_at(v, x, a, s);
    assert(shown(v.mem.objs[id as int], d, h, mm, (r + d) as int));
    assert forall|i: int| 0 <= i < st.obs@.len() && #[trigger] v.ob[i] == id && st.obs@[i].live implies tells(ns, b.q, st.obs@[i].cs@, mask(v.mem.objs[id as int].bytes, h, d, spots_of(b.q, st.obs@)), 0) by {
        assert(private(v.mem, v.l, v.ob[i]));
    }
    lemma_mir_num(ns, st, b, v, p, x, h);
    lemma_with_num(w, p.ch, v.mem, x, h);
    let ch1 = with_num(p.ch, v.mem, x, h);
    let g = ch1.nu[(v.mem, x)];
    assert(told(v, ch1.nu, mm)) by { reveal(mir_ok); }
    assert(ch1.nu.contains_key((v.mem, x)));
    assert(shows_at(v, id, d, g, mm));
    lemma_shows(v.mem.objs[id as int], d, mm, r + d, a, g, n);
    ch1
}

/// **For a read at `off` in the private object `ob`.**
pub proof fn thm_settle_own(w: Side, ns: Seq<Node>, st: SSt, b: Bk, v: Vw, p: Pt, x: PV, ob: usize, off: usize) -> (ch1: Ch)
    requires
        mir_ok(ns, st, b, v, p), obs_ok(v, ns, b.q, st.obs@), pk_ok(v, ns, b.q, PK::Own { ob, off }, x), target(v.mem, x, 0) is Some, st.obs@[ob as int].live,
        forall|k: nat, a: nat| #[trigger] v.kn.copy.contains((k, a)) ==> frozen(v.mem, k),
    ensures
        ch_le(p.ch, ch1), mir_ok(ns, st, b, v, Pt { ch: ch1, ..p }), ch1.nu.contains_key((v.mem, x)),
        forall|e: EEnv| #[trigger] under(w, e, ch1)
            ==> (e.num matches Some(f) && shows_own(f, v.mem, x, ns, b.q, st.obs@[ob as int].cs@, v.mem.objs[v.ob[ob as int] as int].bytes, val(ns, b.q, off) as nat)),
{
    hide(mir_ok);
    hide(cks_ok);
    hide(tells);
    let (id, d) = target(v.mem, x, 0)->Some_0;
    let (cs, bs) = (st.obs@[ob as int].cs@, v.mem.objs[id as int].bytes);
    assert(id == v.ob[ob as int] && d == val(ns, b.q, off) as nat && st.obs@[ob as int].live && private(v.mem, v.l, v.ob[ob as int]));
    let h = word_nums(ns, b.q, spots_of(b.q, st.obs@), cs).skip(d as int);
    lemma_chosen(v, ns, b.q, spots_of(b.q, st.obs@), cs, bs, d);
    assert(shows_at(v, id, d, h, lmem(ns, b.q, st.log@)));
    assert forall|i: int| 0 <= i < st.obs@.len() && #[trigger] v.ob[i] == id && st.obs@[i].live implies tells(ns, b.q, st.obs@[i].cs@, mask(bs, h, d, spots_of(b.q, st.obs@)), 0) by {
        if i < ob { assert(v.ob[i] != v.ob[ob as int]); } else if ob < i { assert(v.ob[ob as int] != v.ob[i]); }
    }
    lemma_mir_num(ns, st, b, v, p, x, h);
    lemma_with_num(w, p.ch, v.mem, x, h);
    let ch1 = with_num(p.ch, v.mem, x, h);
    assert(told_own(v, ch1.nu, ns, b.q, st.obs@)) by { reveal(mir_ok); }
    assert(tells(ns, b.q, cs, mask(bs, ch1.nu[(v.mem, x)], d, spots_of(b.q, st.obs@)), 0)) by { reveal(told_own); assert(ch1.nu.contains_key((v.mem, x)) && v.ob[ob as int] == id); }
    lemma_tells_part(v, ns, b.q, cs, bs, mask(bs, ch1.nu[(v.mem, x)], d, spots_of(b.q, st.obs@)), 0, mask(bs, ch1.nu[(v.mem, x)], d, seq![]), 0);
    ch1
}

} // verus!
