//! **The relation on memory through a step** (docs/x86/calls.md §2.1, stage E2). A load that MIR may make finds the machine's bytes (`thm_load`); a store leaves
//! related memories (`thm_store`); a new local is private (`thm_local`) until a place in the frame is named for it (`thm_see`); what MIR writes to a
//! private object (`thm_private`) and the machine to its frame (`thm_frame`) the other side does not notice; an object that dies takes nothing with it (`thm_kill`).
#[cfg(verus_keep_ghost)]
use crate::abi_val::mem_rd;
#[cfg(verus_keep_ghost)]
use crate::alloc_rep::own;
#[cfg(verus_keep_ghost)]
use crate::ef_leaf::*;
#[cfg(verus_keep_ghost)]
use crate::ef_wrote::*;
#[cfg(verus_keep_ghost)]
use crate::eff_abi::*;
use crate::eff_abi::{Known, Lie};
use crate::state::MState;
#[cfg(verus_keep_ghost)]
use crate::state::{mapped, wrap, writable};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{kill, kill_all, load, new_obj, put_bytes, store, target};
use ctmir::sem_eff::{Mem, OKind, Obj, Prov, AB, PV};
use vstd::prelude::*;

verus! {

// ---- where a pointer leads ----

/// The machine address of the start of the object that `p` leads to, if the machine's word for `p` is `x`.
pub open spec fn base(mem: Mem, p: PV, x: nat) -> int { x - (p.addr - mem.objs[p.prov->Some_0->id as int].addr) }

/// The machine's place of the object.
proof fn lemma_place(kn: Known, mem: Mem, l: Lie, s: MState, p: PV, n: nat, x: nat) -> (a: nat)
    requires mem_rep(kn, mem, l, s), ptr_rep(kn, mem, l, p, x), target(mem, p, n) is Some,
    ensures ({
        let (id, off) = target(mem, p, n)->Some_0;
        let o = mem.objs[id as int];
        &&& x == wrap((a + off) as int) && obj_rep(kn, mem, l, o, a, s) && (o.wr ==> !frozen(mem, id) && writable(s, a as u64, o.size))
        &&& if frozen(mem, id) { kn.copy.contains((id, a)) } else { (l.at)(id) == Some(a) }
    }),
{
    hide(housed);
    hide(obj_rep);
    hide(tight);
    hide(writable);
    let id = target(mem, p, n)->Some_0.0;
    let o = mem.objs[id as int];
    if frozen(mem, id) { choose|a: nat| #[trigger] kn.copy.contains((id, a)) && x == wrap(a + p.addr - o.addr) } else { assert(seen(mem, l, id)); (l.at)(id)->Some_0 }
}

/// **An access that MIR may make the machine may make**: the word for `p` is the address of the same bytes, mapped, and on the same place in a page.
pub proof fn lemma_target(kn: Known, mem: Mem, l: Lie, s: MState, p: PV, n: nat, x: nat)
    requires mem_rep(kn, mem, l, s), ptr_rep(kn, mem, l, p, x), target(mem, p, n) is Some,
    ensures ({
        let (id, off) = target(mem, p, n)->Some_0;
        let (o, a) = (mem.objs[id as int], base(mem, p, x));
        &&& id < mem.objs.len() && p.prov is Some && p.prov->Some_0 is Obj && p.prov->Some_0->id == id && o.live && off == p.addr - o.addr && off + n <= o.size && o.bytes.len() == o.size
        &&& a >= 0 && obj_rep(kn, mem, l, o, a as nat, s) && x == a + off && x + n <= u64::MAX && mapped(s, x as u64, n)
        &&& x % 4096 == p.addr % 4096
        &&& if frozen(mem, id) { kn.copy.contains((id, a as nat)) } else { (l.at)(id) == Some(a as nat) }
        &&& o.wr ==> !frozen(mem, id) && writable(s, x as u64, n)
    }),
{
    hide(mem_rep);
    hide(ptr_rep);
    hide(bytes_rep);
    let (id, off) = target(mem, p, n)->Some_0;
    let o = mem.objs[id as int];
    let a = lemma_place(kn, mem, l, s, p, n, x);
    assert(x == a + off);
    assert(x as int % 4096 == p.addr as int % 4096) by (nonlinear_arith) requires a as int % 4096 == o.addr as int % 4096, x == a + off, off == p.addr - o.addr;
    assert forall|k: int| 0 <= k < n implies s.mem.dom().contains(#[trigger] wrap(x as u64 + k)) && (o.wr ==> s.wr.contains(wrap(x as u64 + k))) by {
        assert(s.mem.dom().contains(wrap(a as u64 + (off + k))));
        if o.wr { assert(s.wr.contains(wrap(a as u64 + (off + k)))); }
    }
}

// ---- loads ----

/// **A load.** `x` is the machine's word for `p`. Every byte that is no part of a pointer is the machine's; the whole is represented.
pub proof fn thm_load(kn: Known, mem: Mem, l: Lie, s: MState, strict: bool, p: PV, n: nat, al: nat, x: nat)
    requires mem_rep(kn, mem, l, s), n > 0, ptr_rep(kn, mem, l, p, x), load(strict, mem, p, n, al) is Ok,
    ensures ({
        let (bs, off) = (load(strict, mem, p, n, al)->Ok_0, target(mem, p, n)->Some_0.1);
        &&& bs.len() == n && 0 < x && x + n <= u64::MAX && mapped(s, x as u64, n) && x % 4096 == p.addr % 4096
        &&& forall|i: int| 0 <= i < n ==> (#[trigger] bs[i] matches AB::By(v, None) ==> s.mem[wrap(x + i)] == v)
        &&& bytes_rep(kn, mem, l, bs, p.addr, mem_rd(s.mem, x as int))
    }),
{
    hide(mem_rep);
    hide(ptr_rep);
    lemma_target(kn, mem, l, s, p, n, x);
    let (id, off) = target(mem, p, n)->Some_0;
    let (o, a) = (mem.objs[id as int], base(mem, p, x));
    let (bs, f, g) = (load(strict, mem, p, n, al)->Ok_0, mem_rd(s.mem, a), mem_rd(s.mem, x as int));
    assert(bs == o.bytes.subrange(off as int, (off + n) as int));
    assert forall|i: int| 0 <= i < n implies (#[trigger] bs[i] matches AB::By(v, None) ==> s.mem[wrap(x + i)] == v) by { assert(byte_rep(kn, mem, l, o.bytes, o.addr, off + i, f)); }
    lemma_part(kn, mem, l, o.bytes, o.addr, off as int, n as int, f, g);
}

/// A part of represented bytes is represented.
pub proof fn lemma_part(kn: Known, mem: Mem, l: Lie, bs: Seq<AB>, ph: nat, off: int, n: int, f: spec_fn(int) -> u8, g: spec_fn(int) -> u8)
    requires bytes_rep(kn, mem, l, bs, ph, f), 0 <= off, 0 <= n, off + n <= bs.len(), forall|i: int| 0 <= i < n ==> #[trigger] g(i) == f(off + i),
    ensures bytes_rep(kn, mem, l, bs.subrange(off, off + n), (ph + off) as nat, g),
{
    hide(ptr_rep);
    let u = bs.subrange(off, off + n);
    assert forall|i: int| 0 <= i < u.len() implies #[trigger] byte_rep(kn, mem, l, u, (ph + off) as nat, i, g) by {
        assert(byte_rep(kn, mem, l, bs, ph, off + i, f));
        assert(g(i) == f(off + i));
        if word_at(u, (ph + off) as nat, i) is Some {
            let w = word_of((ph + off) as nat, i);
            assert(word_of(ph, off + i) == off + w);
            assert(u.subrange(w, w + 8) =~= bs.subrange(off + w, off + w + 8));
            lemma_rd_moved(f, g, off, w, 8);
        }
    }
}

/// Of the address of byte 0 only its place in a word counts.
pub proof fn lemma_phase(kn: Known, mem: Mem, l: Lie, bs: Seq<AB>, ph: nat, ph2: nat, f: spec_fn(int) -> u8)
    requires bytes_rep(kn, mem, l, bs, ph, f), ph % 8 == ph2 % 8,
    ensures bytes_rep(kn, mem, l, bs, ph2, f),
{
    hide(ptr_rep);
    assert forall|i: int| 0 <= i < bs.len() implies #[trigger] byte_rep(kn, mem, l, bs, ph2, i, f) by {
        assert(byte_rep(kn, mem, l, bs, ph, i, f));
        assert(word_of(ph, i) == word_of(ph2, i));
    }
}

/// The same bytes give the same number.
pub proof fn lemma_rd_moved(f: spec_fn(int) -> u8, g: spec_fn(int) -> u8, off: int, i: int, n: nat)
    requires forall|k: int| i <= k < i + n ==> #[trigger] g(k) == f(off + k),
    ensures crate::abi_val::rd_le(g, i, n) == crate::abi_val::rd_le(f, off + i, n),
    decreases n,
{
    if n > 0 { assert(g(i) == f(off + i)); lemma_rd_moved(f, g, off, i + 1, (n - 1) as nat); }
}

// ---- stores ----

/// Between `s` and `t` the machine wrote at most the `n` bytes at `x`.
pub open spec fn wrote_at(s: MState, t: MState, x: nat, n: nat) -> bool {
    t.wr == s.wr && t.mem.dom() == s.mem.dom() && forall|y: u64| s.mem.dom().contains(y) && !(x <= y < x + n) ==> #[trigger] t.mem[y] == s.mem[y]
}

/// Each of the `n` bytes that MIR has at `p` in `mem2` is the machine's in `t`.
pub open spec fn put_rep(kn: Known, mem: Mem, l: Lie, mem2: Mem, t: MState, p: PV, n: nat, x: nat) -> bool {
    let (id, off) = target(mem, p, n)->Some_0;
    forall|i: int| off <= i < off + n ==> #[trigger] byte_rep(kn, mem, l, mem2.objs[id as int].bytes, mem.objs[id as int].addr, i, mem_rd(t.mem, base(mem, p, x)))
}

/// The bytes of a store: `n` of object `id` from `d`.
pub open spec fn hits(id: nat, d: nat, n: nat) -> spec_fn(nat, int) -> bool { |j: nat, i: int| j == id && d <= i < d + n }

/// A store, object by object.
proof fn lemma_store_obj(kn: Known, mem: Mem, l: Lie, s: MState, t: MState, p: PV, bs: Seq<AB>, x: nat, j: nat)
    requires
        mem_rep(kn, mem, l, s), whole_objs(mem), ptr_rep(kn, mem, l, p, x), target(mem, p, bs.len()) is Some, wrote_at(s, t, x, bs.len()), seen(mem, l, j),
        ({ let (id, d) = target(mem, p, bs.len())->Some_0; mem.objs[id as int].wr && put_rep(kn, mem, l, put_bytes(mem, id, d, bs), t, p, bs.len(), x) }),
    ensures ({ let (id, d) = target(mem, p, bs.len())->Some_0; obj_wrote(kn, mem, l, put_bytes(mem, id, d, bs), s, t, j, hits(id, d, bs.len())) }),
{
    hide(housed);
    hide(bytes_rep);
    hide(ptr_rep);
    hide(byte_rep);
    let n = bs.len();
    lemma_target(kn, mem, l, s, p, n, x);
    let (id, d) = target(mem, p, n)->Some_0;
    let (mem2, o, c, hit) = (put_bytes(mem, id, d, bs), mem.objs[j as int], (l.at)(j)->Some_0 as int, hits(id, d, n));
    assert(seen(mem, l, id));
    lemma_extent(kn, mem, l, s, id);
    lemma_extent(kn, mem, l, s, j);
    assert(there(s, c, o.size as int));
    assert forall|i: int| 0 <= i < o.size implies if #[trigger] hit(j, i) { byte_rep(kn, mem, l, mem2.objs[j as int].bytes, o.addr, i, mem_rd(t.mem, c)) }
        else { mem2.objs[j as int].bytes[i] == o.bytes[i] && t.mem[wrap(c + i)] == s.mem[wrap(c + i)] } by {
        let y = wrap(c + i);
        assert(s.mem.dom().contains(wrap(c as u64 + i)));
        assert(y == c + i);
        if j != id { assert(off(extent(mem, l, j), extent(mem, l, id))); }
        if !hit(j, i) { assert(!(x <= y < x + n)); }
    }
}

/// The machine wrote what it may.
proof fn lemma_store_may(kn: Known, mem: Mem, l: Lie, s: MState, t: MState, p: PV, n: nat, x: nat)
    requires mem_rep(kn, mem, l, s), ptr_rep(kn, mem, l, p, x), target(mem, p, n) is Some, wrote_at(s, t, x, n), mem.objs[target(mem, p, n)->Some_0.0 as int].wr,
    ensures forall|y: u64| s.mem.dom().contains(y) && #[trigger] t.mem[y] != s.mem[y] ==> s.wr.contains(y) && (l.heap ==> !own(s, kn.recs, y as int)),
{
    hide(mem_rep);
    hide(ptr_rep);
    hide(obj_rep);
    hide(own);
    lemma_target(kn, mem, l, s, p, n, x);
    let id = target(mem, p, n)->Some_0.0;
    lemma_extent(kn, mem, l, s, id);
    assert forall|y: u64| s.mem.dom().contains(y) && #[trigger] t.mem[y] != s.mem[y] implies s.wr.contains(y) && (l.heap ==> !own(s, kn.recs, y as int)) by {
        assert(s.wr.contains(wrap(x as u64 + (y - x))));
        if l.heap { assert(within(extent(mem, l, id), y as int)); lemma_seen_tight(kn, mem, l, s, id, y as int); }
    }
}

/// **A store**, of `bs` at `p`: the machine may make it (`lemma_target`), and after it the memories are related.
pub proof fn thm_store(kn: Known, mem: Mem, l: Lie, s: MState, t: MState, strict: bool, p: PV, bs: Seq<AB>, al: nat, x: nat)
    requires
        mem_rep(kn, mem, l, s), whole_objs(mem), bs.len() > 0, ptr_rep(kn, mem, l, p, x), store(strict, mem, p, bs, al) is Ok, wrote_at(s, t, x, bs.len()),
        put_rep(kn, mem, l, store(strict, mem, p, bs, al)->Ok_0, t, p, bs.len(), x),
    ensures ({
        let mem2 = store(strict, mem, p, bs, al)->Ok_0;
        &&& mem_rep(kn, mem2, l, t) && whole_objs(mem2) && forall|top: int| #[trigger] low(mem, l, top) ==> low(mem2, l, top)
        &&& forall|q: PV, y: nat| #[trigger] ptr_rep(kn, mem2, l, q, y) == ptr_rep(kn, mem, l, q, y)
    }),
{
    hide(mem_rep);
    hide(ptr_rep);
    hide(obj_rep);
    hide(byte_rep);
    hide(obj_wrote);
    hide(put_rep);
    hide(own);
    let n = bs.len();
    lemma_target(kn, mem, l, s, p, n, x);
    let (id, d) = target(mem, p, n)->Some_0;
    let mem2 = put_bytes(mem, id, d, bs);
    lemma_store_may(kn, mem, l, s, t, p, n, x);
    assert forall|j: nat| #[trigger] seen(mem, l, j) implies obj_wrote(kn, mem, l, mem2, s, t, j, hits(id, d, n)) by { lemma_store_obj(kn, mem, l, s, t, p, bs, x, j); }
    thm_wrote(kn, mem, l, mem2, s, t, hits(id, d, n));
}

// ---- what one side does alone ----

/// Object `k` is MIR's alone: the machine has no place for it.
pub open spec fn private(mem: Mem, l: Lie, k: nat) -> bool { k < mem.objs.len() && (l.at)(k) is None && !frozen(mem, k) }

/// **A write to a private object.**
pub proof fn thm_private(kn: Known, mem: Mem, l: Lie, s: MState, id: nat, off: nat, bs: Seq<AB>)
    requires mem_rep(kn, mem, l, s), whole_objs(mem), private(mem, l, id),
    ensures ({
        let mem2 = put_bytes(mem, id, off, bs);
        &&& mem_rep(kn, mem2, l, s) && whole_objs(mem2) && forall|top: int| #[trigger] low(mem, l, top) ==> low(mem2, l, top)
        &&& forall|q: PV, y: nat| #[trigger] ptr_rep(kn, mem2, l, q, y) == ptr_rep(kn, mem, l, q, y)
    }),
{
    hide(mem_rep);
    hide(ptr_rep);
    let hit = |j: nat, i: int| false;
    thm_wrote(kn, mem, l, put_bytes(mem, id, off, bs), s, s, hit);
}

/// The machine wrote only what is no seen object's and not the allocator's.
pub open spec fn aside(kn: Known, mem: Mem, l: Lie, s: MState, t: MState) -> bool {
    &&& t.wr == s.wr && t.mem.dom() == s.mem.dom()
    &&& forall|y: u64| s.mem.dom().contains(y) && #[trigger] t.mem[y] != s.mem[y] ==>
        s.wr.contains(y) && (l.heap ==> !own(s, kn.recs, y as int)) && forall|j: nat| #[trigger] seen(mem, l, j) ==> !within(extent(mem, l, j), y as int)
}

/// **A write of the machine into its frame**, a spill or a pushed word.
pub proof fn thm_frame(kn: Known, mem: Mem, l: Lie, s: MState, t: MState)
    requires mem_rep(kn, mem, l, s), whole_objs(mem), aside(kn, mem, l, s, t),
    ensures mem_rep(kn, mem, l, t),
{
    hide(mem_rep);
    let hit = |j: nat, i: int| false;
    assert forall|j: nat| #[trigger] seen(mem, l, j) implies obj_wrote(kn, mem, l, mem, s, t, j, hit) by {
        lemma_extent(kn, mem, l, s, j);
        let c = (l.at)(j)->Some_0 as int;
        assert(obj_rep(kn, mem, l, mem.objs[j as int], c as nat, s)) by { reveal(mem_rep); }
        assert forall|i: int| 0 <= i < mem.objs[j as int].size implies t.mem[wrap(c + i)] == #[trigger] s.mem[wrap(c + i)] by {
            assert(s.mem.dom().contains(wrap(c as u64 + i)));
            assert(within(extent(mem, l, j), wrap(c + i) as int));
        }
    }
    thm_wrote(kn, mem, l, mem, s, t, hit);
}

// ---- locals come and go ----

/// `mem2` is `mem` with one more object at the end.
proof fn lemma_push(kn: Known, mem: Mem, l: Lie, o: Obj, s: MState)
    requires mem_rep(kn, mem, l, s), !(o.kind is Heap), o.wr,
    ensures ({
        let mem2 = Mem { objs: mem.objs.push(o), ..mem };
        &&& mem_rep(kn, mem2, l, s) && private(mem2, l, mem.objs.len())
        &&& forall|j: nat| j < mem.objs.len() ==> #[trigger] is_block(mem2, l, j) == is_block(mem, l, j)
        &&& forall|p: PV, y: nat| #[trigger] ptr_rep(kn, mem, l, p, y) ==> ptr_rep(kn, mem2, l, p, y)
    }),
{
    hide(bytes_rep);
    hide(crate::alloc_rep::heap_ok);
    hide(crate::alloc_rep::view);
    hide(loose);
    let (mem2, z) = (Mem { objs: mem.objs.push(o), ..mem }, mem.objs.len());
    assert((l.at)(z) is None);
    assert forall|j: nat| j < z implies mem2.objs[j as int] == mem.objs[j as int] by {}
    assert(ptrs_kept(kn, mem, l, mem2, l));
    assert forall|j: nat| #[trigger] seen(mem2, l, j) == seen(mem, l, j) by {}
    assert forall|j: nat| #[trigger] is_block(mem2, l, j) == is_block(mem, l, j) by {}
    assert forall|j: nat| #[trigger] frozen(mem2, j) == frozen(mem, j) by {}
    assert forall|j: nat, a: nat| j < z && #[trigger] obj_rep(kn, mem, l, mem.objs[j as int], a, s) implies obj_rep(kn, mem2, l, mem2.objs[j as int], a, s) by { lemma_rep_ptrs(kn, mem, l, mem2, l, mem.objs[j as int].bytes, mem.objs[j as int].addr, mem_rd(s.mem, a as int)); }
    assert forall|j: nat| #[trigger] seen(mem2, l, j) implies placed(kn, mem2, l, s, j) && extent(mem2, l, j) == extent(mem, l, j) by {
        assert(seen(mem, l, j));
        assert(obj_rep(kn, mem, l, mem.objs[j as int], (l.at)(j)->Some_0, s));
    }
    assert forall|i: nat, j: nat| #[trigger] seen(mem2, l, i) && #[trigger] seen(mem2, l, j) && i != j implies off(extent(mem2, l, i), extent(mem2, l, j)) by { assert(seen(mem, l, i) && seen(mem, l, j)); }
    assert forall|k: nat, a: nat| #[trigger] kn.copy.contains((k, a)) implies frozen(mem2, k) && mem2.objs[k as int].live && obj_rep(kn, mem2, l, mem2.objs[k as int], a, s) by {
        assert(obj_rep(kn, mem, l, mem.objs[k as int], a, s));
    }
}

proof fn lemma_rep_ptrs(kn: Known, mem: Mem, l: Lie, mem2: Mem, l2: Lie, bs: Seq<AB>, ph: nat, f: spec_fn(int) -> u8)
    requires bytes_rep(kn, mem, l, bs, ph, f), ptrs_kept(kn, mem, l, mem2, l2),
    ensures bytes_rep(kn, mem2, l2, bs, ph, f),
{
    lemma_bytes_kept(kn, mem, l, mem2, l2, bs, ph, f, f);
}

/// **A new local** is private; `top` moves above it.
pub proof fn thm_local(kn: Known, mem: Mem, l: Lie, s: MState, a: nat, n: nat, al: nat, bytes: Seq<AB>)
    requires mem_rep(kn, mem, l, s), whole_objs(mem), new_obj(mem, Some(a), n, al, OKind::Stack, bytes) is Ok,
    ensures ({
        let (id, mem2) = new_obj(mem, Some(a), n, al, OKind::Stack, bytes)->Ok_0;
        &&& id == mem.objs.len() && mem_rep(kn, mem2, l, s) && whole_objs(mem2) && private(mem2, l, id)
        &&& forall|top: int| #[trigger] low(mem, l, top) ==> low(mem2, l, if top >= a + n { top } else { (a + n) as int })
        &&& forall|p: PV, y: nat| #[trigger] ptr_rep(kn, mem, l, p, y) ==> ptr_rep(kn, mem2, l, p, y)
    }),
{
    hide(mem_rep);
    hide(ptr_rep);
    hide(is_block);
    let o = Obj { addr: a, size: n, align: al, live: true, kind: OKind::Stack, wr: true, bytes };
    let (id, mem2) = new_obj(mem, Some(a), n, al, OKind::Stack, bytes)->Ok_0;
    lemma_push(kn, mem, l, o, s);
    assert(mem2.objs == mem.objs.push(o));
    assert forall|top: int| #[trigger] low(mem, l, top) implies low(mem2, l, if top >= a + n { top } else { (a + n) as int }) by {
        assert forall|k: nat| k < mem2.objs.len() && (#[trigger] mem2.objs[k as int]).live && !is_block(mem2, l, k) implies mem2.objs[k as int].addr + mem2.objs[k as int].size <= if top >= a + n { top } else { (a + n) as int } by {
            if k < mem.objs.len() { assert(mem2.objs[k as int] == mem.objs[k as int]); }
        }
    }
}

/// `l`, with the machine's place for object `k`.
pub open spec fn see(l: Lie, k: nat, a: nat) -> Lie { Lie { at: |j: nat| if j == k { Some(a) } else { (l.at)(j) }, ..l } }

/// **A private object gets a place in the machine**, from which on pointers to it have a meaning: where the machine already has its bytes, and no other
/// object nor the allocator has any.
pub proof fn thm_see(kn: Known, mem: Mem, l: Lie, s: MState, k: nat, a: nat)
    requires
        mem_rep(kn, mem, l, s), private(mem, l, k), mem.objs[k as int].live, !(mem.objs[k as int].kind is Heap), placed(kn, mem, see(l, k, a), s, k),
        forall|j: nat| #[trigger] seen(mem, l, j) ==> off(extent(mem, l, j), (a as int, mem.objs[k as int].size as int)),
    ensures
        mem_rep(kn, mem, see(l, k, a), s), forall|top: int| #[trigger] low(mem, l, top) ==> low(mem, see(l, k, a), top),
        forall|p: PV, y: nat| #[trigger] ptr_rep(kn, mem, l, p, y) ==> ptr_rep(kn, mem, see(l, k, a), p, y),
{
    hide(bytes_rep);
    hide(crate::alloc_rep::heap_ok);
    hide(crate::alloc_rep::view);
    hide(loose);
    let l2 = see(l, k, a);
    assert(ptrs_kept(kn, mem, l, mem, l2));
    assert forall|j: nat| #[trigger] seen(mem, l2, j) == (j == k || seen(mem, l, j)) by {}
    assert forall|j: nat| #[trigger] is_block(mem, l2, j) == is_block(mem, l, j) by {}
    assert forall|j: nat| #[trigger] seen(mem, l2, j) implies placed(kn, mem, l2, s, j) by {
        if j != k { assert(seen(mem, l, j)); assert(placed(kn, mem, l, s, j)); assert(extent(mem, l2, j) == extent(mem, l, j)); lemma_rep_ptrs(kn, mem, l, mem, l2, mem.objs[j as int].bytes, mem.objs[j as int].addr, mem_rd(s.mem, (l.at)(j)->Some_0 as int)); }
    }
    assert forall|i: nat, j: nat| #[trigger] seen(mem, l2, i) && #[trigger] seen(mem, l2, j) && i != j implies off(extent(mem, l2, i), extent(mem, l2, j)) by {
        if i != k { assert(seen(mem, l, i)); assert(extent(mem, l2, i) == extent(mem, l, i)); }
        if j != k { assert(seen(mem, l, j)); assert(extent(mem, l2, j) == extent(mem, l, j)); }
    }
    assert forall|j: nat, c: nat| #[trigger] kn.copy.contains((j, c)) implies obj_rep(kn, mem, l2, mem.objs[j as int], c, s) by {
        assert(obj_rep(kn, mem, l, mem.objs[j as int], c, s));
        lemma_rep_ptrs(kn, mem, l, mem, l2, mem.objs[j as int].bytes, mem.objs[j as int].addr, mem_rd(s.mem, c as int));
    }
}

/// **An object dies** that is no heap block and no constant: a pointer to it may from then on be any word.
pub proof fn thm_kill(kn: Known, mem: Mem, l: Lie, s: MState, k: nat)
    requires mem_rep(kn, mem, l, s), whole_objs(mem), k < mem.objs.len() ==> !(mem.objs[k as int].kind is Heap) && !frozen(mem, k),
    ensures
        mem_rep(kn, kill(mem, k), l, s), whole_objs(kill(mem, k)), forall|top: int| #[trigger] low(mem, l, top) ==> low(kill(mem, k), l, top),
        forall|p: PV, y: nat| #[trigger] ptr_rep(kn, mem, l, p, y) ==> ptr_rep(kn, kill(mem, k), l, p, y),
{
    hide(bytes_rep);
    hide(crate::alloc_rep::heap_ok);
    hide(crate::alloc_rep::view);
    hide(loose);
    if k < mem.objs.len() {
        let mem2 = kill(mem, k);
        assert forall|j: nat| j < mem.objs.len() && j != k implies mem2.objs[j as int] == mem.objs[j as int] by {}
        assert forall|j: nat| #[trigger] frozen(mem2, j) == frozen(mem, j) by {}
        assert(ptrs_kept(kn, mem, l, mem2, l));
        assert forall|j: nat| #[trigger] seen(mem2, l, j) == (j != k && seen(mem, l, j)) by {}
        assert forall|j: nat| #[trigger] is_block(mem2, l, j) == is_block(mem, l, j) by {}
        assert forall|j: nat| #[trigger] seen(mem2, l, j) implies placed(kn, mem2, l, s, j) && extent(mem2, l, j) == extent(mem, l, j) by {
            assert(seen(mem, l, j) && placed(kn, mem, l, s, j));
            lemma_rep_ptrs(kn, mem, l, mem2, l, mem.objs[j as int].bytes, mem.objs[j as int].addr, mem_rd(s.mem, (l.at)(j)->Some_0 as int));
        }
        assert forall|i: nat, j: nat| #[trigger] seen(mem2, l, i) && #[trigger] seen(mem2, l, j) && i != j implies off(extent(mem2, l, i), extent(mem2, l, j)) by { assert(seen(mem, l, i) && seen(mem, l, j)); }
        assert forall|j: nat, c: nat| #[trigger] kn.copy.contains((j, c)) implies frozen(mem2, j) && mem2.objs[j as int].live && obj_rep(kn, mem2, l, mem2.objs[j as int], c, s) by {
            assert(frozen(mem, j) && obj_rep(kn, mem, l, mem.objs[j as int], c, s));
            lemma_rep_ptrs(kn, mem, l, mem2, l, mem.objs[j as int].bytes, mem.objs[j as int].addr, mem_rd(s.mem, c as int));
        }
        assert forall|top: int| #[trigger] low(mem, l, top) implies low(mem2, l, top) by {
            assert forall|j: nat| j < mem2.objs.len() && (#[trigger] mem2.objs[j as int]).live && !is_block(mem2, l, j) implies mem2.objs[j as int].addr + mem2.objs[j as int].size <= top by { assert(mem.objs[j as int].live && !is_block(mem, l, j)); }
        }
    }
}

/// The locals of a frame die together.
pub proof fn thm_kill_all(kn: Known, mem: Mem, l: Lie, s: MState, ids: Seq<nat>, n: nat)
    requires
        mem_rep(kn, mem, l, s), whole_objs(mem), n <= ids.len(),
        forall|i: int| 0 <= i < ids.len() && (#[trigger] ids[i]) < mem.objs.len() ==> !(mem.objs[ids[i] as int].kind is Heap) && !frozen(mem, ids[i]),
    ensures
        mem_rep(kn, kill_all(mem, ids, n), l, s), whole_objs(kill_all(mem, ids, n)), forall|top: int| #[trigger] low(mem, l, top) ==> low(kill_all(mem, ids, n), l, top),
        forall|p: PV, y: nat| #[trigger] ptr_rep(kn, mem, l, p, y) ==> ptr_rep(kn, kill_all(mem, ids, n), l, p, y),
        kill_all(mem, ids, n).objs.len() == mem.objs.len(),
        forall|k: int| 0 <= k < mem.objs.len() ==> (#[trigger] kill_all(mem, ids, n).objs[k]) == (Obj { live: kill_all(mem, ids, n).objs[k].live, ..mem.objs[k] }),
    decreases n,
{
    hide(mem_rep);
    hide(ptr_rep);
    hide(low);
    if n > 0 {
        thm_kill_all(kn, mem, l, s, ids, (n - 1) as nat);
        let m1 = kill_all(mem, ids, (n - 1) as nat);
        let k = ids[n - 1];
        if k < mem.objs.len() { assert(m1.objs[k as int] == Obj { live: m1.objs[k as int].live, ..mem.objs[k as int] }); }
        thm_kill(kn, m1, l, s, k);
    }
}

} // verus!
