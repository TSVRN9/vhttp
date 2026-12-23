//! **The kernel's reads and writes under the relation on memory** (docs/x86/calls.md §2.1). A system call takes addresses, MIR's in `ctmir::sem_eff_sys` and the machine's
//! in `sys`, which are not the same numbers: `buf` says that two stand for the same bytes. What MIR's kernel reads there the machine's reads (`lemma_kread`), and
//! after both have written the memories are related (`thm_outs`).
#[cfg(verus_keep_ghost)]
use crate::abi_val::mem_rd;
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
use crate::sys::{bytes, can_read, can_write};
#[cfg(verus_keep_ghost)]
use crate::whole::mem_apart;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::room;
use ctmir::sem_eff::{Mem, Obj, AB};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_sys::{can_w, holds, kread, kwrite, obj_at, outs_apart, total, write_outs};
#[cfg(verus_keep_ghost)]
use ctmir::sem_heap::apart;
#[cfg(verus_keep_ghost)]
use crate::ef_older::*;
use vstd::prelude::*;

verus! {

// ---- one buffer on both sides ----

/// The `n` bytes at MIR's address `a` are in object `id`, and the machine has them at `m`.
pub open spec fn lies(kn: Known, mem: Mem, l: Lie, a: nat, m: u64, n: nat, id: nat) -> bool {
    id < mem.objs.len() && {
        let o = mem.objs[id as int];
        &&& holds(o, a, n, false)
        &&& if frozen(mem, id) { exists|c: nat| #[trigger] kn.copy.contains((id, c)) && m == c + (a - o.addr) } else { (l.at)(id) matches Some(c) && m == c + (a - o.addr) }
    }
}

/// `a` and `m` are the same `n` bytes; null for null.
pub open spec fn buf(kn: Known, mem: Mem, l: Lie, a: nat, m: u64, n: nat) -> bool {
    (a == 0 <==> m == 0) && (n > 0 ==> exists|id: nat| #[trigger] lies(kn, mem, l, a, m, n, id))
}

proof fn lemma_find<T>(s: Seq<T>, p: spec_fn(T) -> bool, k: nat)
    ensures match ctmir::sem::find_from(s, p, k) { Some(i) => k <= i < s.len() && p(s[i as int]), None => forall|i: int| k <= i < s.len() ==> !#[trigger] p(s[i]) },
    decreases s.len() - k,
{
    if k < s.len() && !p(s[k as int]) { lemma_find(s, p, k + 1); }
}

proof fn lemma_obj_at(mem: Mem, a: nat, n: nat, w: bool)
    ensures match obj_at(mem, a, n, w) { Some(k) => k < mem.objs.len() && holds(mem.objs[k as int], a, n, w), None => forall|k: int| 0 <= k < mem.objs.len() ==> !holds(#[trigger] mem.objs[k], a, n, w) },
{
    let p = |o: Obj| holds(o, a, n, w);
    lemma_find(mem.objs, p, 0);
    if obj_at(mem, a, n, w) is None { assert forall|k: int| 0 <= k < mem.objs.len() implies !holds(#[trigger] mem.objs[k], a, n, w) by { assert(!p(mem.objs[k])); } }
}

/// Two live objects that share an address are one.
proof fn lemma_one(mem: Mem, i: nat, j: nat, x: int)
    requires
        mem_apart(mem), i < mem.objs.len(), j < mem.objs.len(), mem.objs[i as int].live, mem.objs[j as int].live,
        mem.objs[i as int].addr <= x < mem.objs[i as int].addr + mem.objs[i as int].size, mem.objs[j as int].addr <= x < mem.objs[j as int].addr + mem.objs[j as int].size,
    ensures i == j,
{
    if i != j {
        let (o, q) = (mem.objs[i as int], mem.objs[j as int]);
        let m1 = Mem { objs: mem.objs.update(i as int, Obj { live: false, ..o }), ..mem };
        assert(room(m1, o.addr, o.size, o.align));
        assert(m1.objs[j as int] == q);
    }
}

/// The object found at `a` is the one `lies` names.
pub proof fn lemma_found(kn: Known, mem: Mem, l: Lie, a: nat, m: u64, n: nat, id: nat, w: bool)
    requires mem_apart(mem), n > 0, lies(kn, mem, l, a, m, n, id), obj_at(mem, a, n, w) is Some,
    ensures obj_at(mem, a, n, w) == Some(id), w ==> mem.objs[id as int].wr && !frozen(mem, id),
{
    lemma_obj_at(mem, a, n, w);
    lemma_one(mem, id, obj_at(mem, a, n, w)->Some_0, a as int);
}

/// The machine has the bytes, mapped, and what MIR knows of them.
pub proof fn lemma_lies(kn: Known, mem: Mem, l: Lie, s: MState, a: nat, m: u64, n: nat, id: nat)
    requires mem_rep(kn, mem, l, s), n > 0, lies(kn, mem, l, a, m, n, id),
    ensures
        0 < m && m + n <= u64::MAX, mapped(s, m, n), mem.objs[id as int].wr && !frozen(mem, id) ==> writable(s, m, n) && seen(mem, l, id),
        forall|i: int| 0 <= i < n ==> (mem.objs[id as int].bytes[a - mem.objs[id as int].addr + i] matches AB::By(v, None) ==> #[trigger] s.mem[wrap(m + i)] == v),
{
    hide(housed);
    hide(ptr_rep);
    let o = mem.objs[id as int];
    let c = if frozen(mem, id) { choose|c: nat| #[trigger] kn.copy.contains((id, c)) && m == c + (a - o.addr) } else { (l.at)(id)->Some_0 };
    if !frozen(mem, id) { assert(seen(mem, l, id)); }
    assert(obj_rep(kn, mem, l, o, c, s));
    let d = a - o.addr;
    assert forall|i: int| 0 <= i < n implies s.mem.dom().contains(#[trigger] wrap(m + i)) by { assert(s.mem.dom().contains(wrap(c as u64 + (d + i)))); }
    if o.wr && !frozen(mem, id) { assert forall|i: int| 0 <= i < n implies s.wr.contains(#[trigger] wrap(m + i)) by { assert(s.wr.contains(wrap(c as u64 + (d + i)))); } }
    assert forall|i: int| 0 <= i < n implies (o.bytes[d + i] matches AB::By(v, None) ==> #[trigger] s.mem[wrap(m + i)] == v) by { assert(byte_rep(kn, mem, l, o.bytes, o.addr, d + i, mem_rd(s.mem, c as int))); }
}

// ---- reads ----

/// None of the `n` bytes is part of a pointer. (The kernel sends those of a pointer as numbers, and MIR's address is another number.)
pub open spec fn plain(mem: Mem, a: nat, n: nat) -> bool {
    n > 0 ==> (obj_at(mem, a, n, false) matches Some(k) ==> forall|i: int| 0 <= i < n ==> (#[trigger] mem.objs[k as int].bytes[a - mem.objs[k as int].addr + i] matches AB::By(_, p) ==> p is None))
}

/// **The kernel reads the same**.
pub proof fn lemma_kread(kn: Known, mem: Mem, l: Lie, s: MState, a: nat, m: u64, n: nat)
    requires mem_rep(kn, mem, l, s), mem_apart(mem), buf(kn, mem, l, a, m, n), plain(mem, a, n), kread(mem, a, n) is Some,
    ensures can_read(s, m, n), bytes(s, m, n) == kread(mem, a, n)->Some_0,
{
    hide(mem_rep);
    if n > 0 {
        let id = choose|id: nat| #[trigger] lies(kn, mem, l, a, m, n, id);
        lemma_found(kn, mem, l, a, m, n, id, false);
        lemma_lies(kn, mem, l, s, a, m, n, id);
        let o = mem.objs[id as int];
        let bs = o.bytes.subrange(a - o.addr, a - o.addr + n);
        assert forall|i: int| 0 <= i < n implies bytes(s, m, n)[i] == (#[trigger] bs[i])->By_0 by {
            assert(bs[i] == o.bytes[a - o.addr + i]);
            assert(bs[i] is By);
            assert(s.mem[wrap(m + i)] == bs[i]->By_0);
        }
        assert(bytes(s, m, n) =~= kread(mem, a, n)->Some_0);
    } else {
        assert(bytes(s, m, n) =~= kread(mem, a, n)->Some_0);
    }
}

/// **The kernel may write there**.
pub proof fn lemma_can_w(kn: Known, mem: Mem, l: Lie, s: MState, a: nat, m: u64, n: nat)
    requires mem_rep(kn, mem, l, s), mem_apart(mem), buf(kn, mem, l, a, m, n), can_w(mem, a, n),
    ensures can_write(s, m, n),
{
    hide(mem_rep);
    if n > 0 {
        let id = choose|id: nat| #[trigger] lies(kn, mem, l, a, m, n, id);
        lemma_found(kn, mem, l, a, m, n, id, true);
        lemma_lies(kn, mem, l, s, a, m, n, id);
    }
}

// ---- writes ----

pub open spec fn in_out(o: (nat, nat), x: int) -> bool { o.0 <= x < o.0 + o.1 }

/// What the first `k` buffers of `outs` leave at MIR's address `x`, which had `b`.
pub open spec fn byte_after(b: AB, outs: Seq<(nat, nat)>, ns: Seq<nat>, got: Seq<u8>, k: nat, x: int) -> AB
    decreases k,
{
    if k == 0 || k > outs.len() || k > ns.len() { b } else if in_out(outs[k - 1], x) {
        let i = x - outs[k - 1].0;
        if i < ns[k - 1] { AB::By(got[total(ns, (k - 1) as nat) + i], None) } else { AB::Un }
    } else { byte_after(b, outs, ns, got, (k - 1) as nat, x) }
}

/// `m1` is `mem` after the first `k` buffers.
pub open spec fn after(mem: Mem, m1: Mem, outs: Seq<(nat, nat)>, ns: Seq<nat>, got: Seq<u8>, k: nat) -> bool {
    &&& m1.maps == mem.maps && m1.objs.len() == mem.objs.len()
    &&& forall|j: int| 0 <= j < mem.objs.len() ==> (#[trigger] m1.objs[j]) == (Obj { bytes: m1.objs[j].bytes, ..mem.objs[j] }) && m1.objs[j].bytes.len() == mem.objs[j].bytes.len()
        && (!mem.objs[j].wr ==> m1.objs[j] == mem.objs[j])
    &&& forall|j: int, i: int| 0 <= j < mem.objs.len() && mem.objs[j].live && 0 <= i < mem.objs[j].bytes.len() ==>
        #[trigger] m1.objs[j].bytes[i] == byte_after(mem.objs[j].bytes[i], outs, ns, got, k, mem.objs[j].addr + i)
}

/// `write_outs`, byte by byte.
proof fn lemma_write_outs(mem: Mem, outs: Seq<(nat, nat)>, ns: Seq<nat>, got: Seq<u8>, k: nat)
    requires
        mem_apart(mem), whole_objs(mem), k <= outs.len(), ns.len() == outs.len(), forall|i: int| 0 <= i < outs.len() ==> can_w(mem, (#[trigger] outs[i]).0, outs[i].1),
        forall|i: int| 0 <= i < ns.len() ==> #[trigger] ns[i] <= outs[i].1, got.len() == total(ns, ns.len()),
    ensures after(mem, write_outs(mem, outs, ns, got, k), outs, ns, got, k),
    decreases k,
{
    if k > 0 {
        let c = (k - 1) as nat;
        lemma_write_outs(mem, outs, ns, got, c);
        let m1 = write_outs(mem, outs, ns, got, c);
        let (a, n, at) = (outs[c as int].0, outs[c as int].1, total(ns, c));
        lemma_total(ns, k, ns.len());
        assert(total(ns, k) == at + ns[c as int]) ;
        let bs = got.subrange(at as int, (at + ns[c as int]) as int);
        let m2 = kwrite(m1, a, n, bs);
        assert(m2 == write_outs(mem, outs, ns, got, k));
        if n > 0 {
            assert(can_w(mem, a, n));
            lemma_obj_at(mem, a, n, true);
            lemma_obj_at(m1, a, n, true);
            let id0 = obj_at(mem, a, n, true)->Some_0;
            assert(holds(m1.objs[id0 as int], a, n, true));
            let id = obj_at(m1, a, n, true)->Some_0;
            assert(m1.objs[id as int].live && mem.objs[id as int].live);
            lemma_one(mem, id0, id, a as int);
            assert forall|j: int, i: int| 0 <= j < mem.objs.len() && mem.objs[j].live && 0 <= i < mem.objs[j].bytes.len() implies
                #[trigger] m2.objs[j].bytes[i] == byte_after(mem.objs[j].bytes[i], outs, ns, got, k, mem.objs[j].addr + i) by {
                let x = mem.objs[j].addr + i;
                assert(m1.objs[j].bytes[i] == byte_after(mem.objs[j].bytes[i], outs, ns, got, c, x));
                if in_out(outs[c as int], x) { lemma_one(mem, id, j as nat, x); }
            }
        }
    }
}

proof fn lemma_total(ns: Seq<nat>, i: nat, j: nat)
    requires i <= j <= ns.len(),
    ensures total(ns, i) <= total(ns, j),
    decreases j - i,
{
    if i < j { lemma_total(ns, i, (j - 1) as nat); }
}

/// A byte in no buffer is as it was; one in buffer `q`, the only one, has what was delivered there.
proof fn lemma_byte_after(b: AB, outs: Seq<(nat, nat)>, ns: Seq<nat>, got: Seq<u8>, k: nat, x: int, q: int)
    requires k <= outs.len(), ns.len() == outs.len(), outs_apart(outs), 0 <= q < k ==> in_out(outs[q], x), !(0 <= q < k) ==> forall|i: int| 0 <= i < k ==> !in_out(#[trigger] outs[i], x),
    ensures
        byte_after(b, outs, ns, got, k, x) == if 0 <= q < k { if x - outs[q].0 < ns[q] { AB::By(got[total(ns, q as nat) + (x - outs[q].0)], None) } else { AB::Un } } else { b },
    decreases k,
{
    if k > 0 {
        let c = (k - 1) as nat;
        if q == c { } else {
            if 0 <= q < c { assert(!in_out(outs[c as int], x)) by { assert(outs[q].1 > 0); if outs[c as int].1 > 0 { assert(apart(outs[q].0, outs[q].1, outs[c as int].0, outs[c as int].1)); } } }
            lemma_byte_after(b, outs, ns, got, c, x, q);
        }
    }
}

/// The machine has at `ms` what `got` says was delivered.
pub open spec fn gets(t: MState, ms: Seq<u64>, ns: Seq<nat>, got: Seq<u8>) -> bool {
    forall|k: int, i: int| 0 <= k < ns.len() && 0 <= i < ns[k] ==> #[trigger] t.mem[wrap(#[trigger] ms[k] + i)] == got[total(ns, k as nat) + i]
}

/// The buffers `outs`, which the machine has at `ms`, are there and may be written.
pub open spec fn outs_ok(kn: Known, mem: Mem, l: Lie, outs: Seq<(nat, nat)>, ms: Seq<u64>) -> bool {
    &&& ms.len() == outs.len() && outs_apart(outs)
    &&& forall|k: int| 0 <= k < outs.len() ==> can_w(mem, (#[trigger] outs[k]).0, outs[k].1) && buf(kn, mem, l, outs[k].0, ms[k], outs[k].1)
}

/// The machine changed nothing outside the buffers.
pub open spec fn only_outs(s: MState, t: MState, outs: Seq<(nat, nat)>, ms: Seq<u64>) -> bool {
    &&& t.wr == s.wr && t.mem.dom() == s.mem.dom()
    &&& forall|x: u64| s.mem.dom().contains(x) && #[trigger] t.mem[x] != s.mem[x] ==> exists|k: int| 0 <= k < outs.len() && ms[k] <= x < ms[k] + (#[trigger] outs[k]).1
}

pub open spec fn hit_of(mem: Mem, outs: Seq<(nat, nat)>) -> spec_fn(nat, int) -> bool {
    |j: nat, i: int| exists|k: int| 0 <= k < outs.len() && in_out(#[trigger] outs[k], mem.objs[j as int].addr + i)
}

/// Buffer `k` that holds MIR's address `x` of the seen object `j` is in `j`, and the machine has it where it has `x`.
proof fn lemma_out_in(kn: Known, mem: Mem, l: Lie, s: MState, outs: Seq<(nat, nat)>, ms: Seq<u64>, k: int, j: nat, i: int)
    requires
        mem_rep(kn, mem, l, s), mem_apart(mem), outs_ok(kn, mem, l, outs, ms), 0 <= k < outs.len(), seen(mem, l, j), 0 <= i < mem.objs[j as int].size,
        in_out(outs[k], mem.objs[j as int].addr + i),
    ensures obj_at(mem, outs[k].0, outs[k].1, true) == Some(j), (l.at)(j)->Some_0 + i == ms[k] + (mem.objs[j as int].addr + i - outs[k].0),
{
    hide(mem_rep);
    let (a, n) = outs[k];
    let id = choose|id: nat| #[trigger] lies(kn, mem, l, a, ms[k], n, id);
    lemma_found(kn, mem, l, a, ms[k], n, id, true);
    lemma_one(mem, id, j, mem.objs[j as int].addr + i);
}

/// Some buffer has room.
pub open spec fn some_out(outs: Seq<(nat, nat)>, k: nat) -> bool { exists|i: int| 0 <= i < k && (#[trigger] outs[i]).1 > 0 }

/// What the first `k` buffers leave of MIR's memory: no object moves, none that MIR has alone changes, and it is another memory if one of them has room.
pub open spec fn outs_left(mem: Mem, l: Lie, m1: Mem, outs: Seq<(nat, nat)>, k: nat) -> bool {
    older(mem, m1) && m1.objs.len() == mem.objs.len() && (m1 == mem ==> !some_out(outs, k)) && forall|j: nat| j < mem.objs.len() && #[trigger] (l.at)(j) is None ==> m1.objs[j as int] == mem.objs[j as int]
}

/// The object that a buffer with room is found in, also after other writes, is one that the machine has.
proof fn lemma_out_obj(kn: Known, mem: Mem, l: Lie, outs: Seq<(nat, nat)>, ms: Seq<u64>, ns: Seq<nat>, got: Seq<u8>, m1: Mem, c: nat)
    requires mem_apart(mem), outs_ok(kn, mem, l, outs, ms), c < outs.len(), outs[c as int].1 > 0, after(mem, m1, outs, ns, got, c),
    ensures obj_at(m1, outs[c as int].0, outs[c as int].1, true) matches Some(id) && id < mem.objs.len() && (l.at)(id) is Some,
{
    let (a, n) = outs[c as int];
    assert(can_w(mem, a, n) && buf(kn, mem, l, a, ms[c as int], n));
    let id0 = choose|id: nat| #[trigger] lies(kn, mem, l, a, ms[c as int], n, id);
    lemma_found(kn, mem, l, a, ms[c as int], n, id0, true);
    lemma_obj_at(mem, a, n, true);
    lemma_obj_at(m1, a, n, true);
    assert(holds(m1.objs[id0 as int], a, n, true));
    let id = obj_at(m1, a, n, true)->Some_0;
    assert(m1.objs[id as int].live && mem.objs[id as int].live);
    lemma_one(mem, id0, id, a as int);
}

/// **What the kernel's writes leave of MIR's memory.**
pub proof fn lemma_outs_left(kn: Known, mem: Mem, l: Lie, outs: Seq<(nat, nat)>, ms: Seq<u64>, ns: Seq<nat>, got: Seq<u8>, k: nat)
    requires
        mem_apart(mem), whole_objs(mem), outs_ok(kn, mem, l, outs, ms), k <= outs.len(), ns.len() == outs.len(), forall|i: int| 0 <= i < ns.len() ==> #[trigger] ns[i] <= outs[i].1,
        got.len() == total(ns, ns.len()),
    ensures outs_left(mem, l, write_outs(mem, outs, ns, got, k), outs, k),
    decreases k,
{
    if k == 0 { lemma_older_refl(mem); } else {
        let c = (k - 1) as nat;
        lemma_outs_left(kn, mem, l, outs, ms, ns, got, c);
        lemma_write_outs(mem, outs, ns, got, c);
        let m1 = write_outs(mem, outs, ns, got, c);
        let (a, n, at) = (outs[c as int].0, outs[c as int].1, total(ns, c));
        let bs = got.subrange(at as int, (at + ns[c as int]) as int);
        let m2 = write_outs(mem, outs, ns, got, k);
        assert(m2 == kwrite(m1, a, n, bs));
        if n > 0 {
            lemma_out_obj(kn, mem, l, outs, ms, ns, got, m1, c);
            let id = obj_at(m1, a, n, true)->Some_0;
            let (o, cs) = ((a - m1.objs[id as int].addr) as nat, Seq::new(n, |i: int| if i < bs.len() { AB::By(bs[i], None) } else { AB::Un }));
            assert(m2 == ctmir::sem_eff::put_bytes(m1, id, o, cs));
            lemma_older_put(m1, id, o, cs);
            lemma_older_trans(mem, m1, m2);
            if m2 == mem { lemma_older_anti(mem, m1); }
        } else if some_out(outs, k) {
            let i = choose|i: int| 0 <= i < k && (#[trigger] outs[i]).1 > 0;
            assert(i < c);
        }
    }
}

/// The machine's byte `x`, in buffer `k`, is in a seen object that may be written.
pub proof fn lemma_out_seen(kn: Known, mem: Mem, l: Lie, s: MState, outs: Seq<(nat, nat)>, ms: Seq<u64>, k: int, x: u64) -> (j: nat)
    requires mem_rep(kn, mem, l, s), mem_apart(mem), outs_ok(kn, mem, l, outs, ms), 0 <= k < outs.len(), ms[k] <= x < ms[k] + outs[k].1,
    ensures
        seen(mem, l, j), mem.objs[j as int].wr, s.wr.contains(x), within(extent(mem, l, j), x as int), (l.at)(j)->Some_0 <= x < (l.at)(j)->Some_0 + mem.objs[j as int].size,
        in_out(outs[k], mem.objs[j as int].addr + (x - (l.at)(j)->Some_0)),
{
    let (a, n) = outs[k];
    let id = choose|id: nat| #[trigger] lies(kn, mem, l, a, ms[k], n, id);
    lemma_found(kn, mem, l, a, ms[k], n, id, true);
    lemma_lies(kn, mem, l, s, a, ms[k], n, id);
    lemma_extent(kn, mem, l, s, id);
    assert(s.wr.contains(wrap(ms[k] + (x - ms[k]))));
    id
}

proof fn lemma_outs_obj(kn: Known, mem: Mem, l: Lie, s: MState, t: MState, outs: Seq<(nat, nat)>, ms: Seq<u64>, ns: Seq<nat>, got: Seq<u8>, j: nat)
    requires
        mem_rep(kn, mem, l, s), mem_apart(mem), whole_objs(mem), outs_ok(kn, mem, l, outs, ms), only_outs(s, t, outs, ms), gets(t, ms, ns, got), ns.len() == outs.len(),
        after(mem, write_outs(mem, outs, ns, got, ns.len()), outs, ns, got, ns.len()), seen(mem, l, j),
    ensures obj_wrote(kn, mem, l, write_outs(mem, outs, ns, got, ns.len()), s, t, j, hit_of(mem, outs)),
{
    hide(mem_rep);
    hide(ptr_rep);
    let (hit, mem2) = (hit_of(mem, outs), write_outs(mem, outs, ns, got, ns.len()));
    let (o, o2, a) = (mem.objs[j as int], mem2.objs[j as int], (l.at)(j)->Some_0 as int);
    assert(there(s, a, o.size as int)) by { reveal(mem_rep); assert(obj_rep(kn, mem, l, o, a as nat, s)); }
    assert forall|i: int| 0 <= i < o.size implies if #[trigger] hit(j, i) { byte_rep(kn, mem, l, o2.bytes, o.addr, i, mem_rd(t.mem, a)) } else { o2.bytes[i] == o.bytes[i] && t.mem[wrap(a + i)] == s.mem[wrap(a + i)] } by {
        let x = o.addr + i;
        assert(o2.bytes[i] == byte_after(o.bytes[i], outs, ns, got, ns.len(), x));
        if hit(j, i) {
            let k = choose|k: int| 0 <= k < outs.len() && in_out(#[trigger] outs[k], x);
            lemma_byte_after(o.bytes[i], outs, ns, got, ns.len(), x, k);
            lemma_out_in(kn, mem, l, s, outs, ms, k, j, i);
            if x - outs[k].0 < ns[k] { assert(t.mem[wrap(ms[k] + (x - outs[k].0))] == got[total(ns, k as nat) + (x - outs[k].0)]); }
        } else {
            lemma_byte_after(o.bytes[i], outs, ns, got, ns.len(), x, -1);
            let y = wrap(a + i);
            assert(y == a + i);
            assert(s.mem.dom().contains(wrap(a as u64 + i)));
            if t.mem[y] != s.mem[y] {
                let k = choose|k: int| 0 <= k < outs.len() && ms[k] <= y < ms[k] + (#[trigger] outs[k]).1;
                let j2 = lemma_out_seen(kn, mem, l, s, outs, ms, k, y);
                assert(within(extent(mem, l, j), y as int)) by { lemma_extent(kn, mem, l, s, j); }
                if j2 != j { assert(off(extent(mem, l, j), extent(mem, l, j2))) by { reveal(mem_rep); } }
            }
        }
    }
}

/// **After the kernel has written the memories are related.** `ns[k]` bytes of `got` went into buffer `k`; the rest of a buffer is unknown to MIR.
#[verifier::spinoff_prover]
pub proof fn thm_outs(kn: Known, mem: Mem, l: Lie, s: MState, t: MState, outs: Seq<(nat, nat)>, ms: Seq<u64>, ns: Seq<nat>, got: Seq<u8>)
    requires
        mem_rep(kn, mem, l, s), mem_apart(mem), whole_objs(mem), outs_ok(kn, mem, l, outs, ms), only_outs(s, t, outs, ms), gets(t, ms, ns, got),
        ns.len() == outs.len(), got.len() == total(ns, ns.len()), forall|i: int| 0 <= i < ns.len() ==> #[trigger] ns[i] <= outs[i].1,
    ensures
        ({ let mem2 = write_outs(mem, outs, ns, got, ns.len()); mem_rep(kn, mem2, l, t) && whole_objs(mem2) && forall|top: int| #[trigger] low(mem, l, top) ==> low(mem2, l, top) }),
{
    hide(mem_rep);
    hide(obj_wrote);
    let (hit, mem2) = (hit_of(mem, outs), write_outs(mem, outs, ns, got, ns.len()));
    lemma_write_outs(mem, outs, ns, got, ns.len());
    assert forall|j: nat| #[trigger] seen(mem, l, j) implies obj_wrote(kn, mem, l, mem2, s, t, j, hit) by { lemma_outs_obj(kn, mem, l, s, t, outs, ms, ns, got, j); }
    assert forall|x: u64| s.mem.dom().contains(x) && #[trigger] t.mem[x] != s.mem[x] implies s.wr.contains(x) && (l.heap ==> !crate::alloc_rep::own(s, kn.recs, x as int)) by {
        let k = choose|k: int| 0 <= k < outs.len() && ms[k] <= x < ms[k] + (#[trigger] outs[k]).1;
        let j = lemma_out_seen(kn, mem, l, s, outs, ms, k, x);
        if l.heap { lemma_seen_tight(kn, mem, l, s, j, x as int); }
    }
    thm_wrote(kn, mem, l, mem2, s, t, hit);
}

} // verus!
