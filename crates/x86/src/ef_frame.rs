//! **Where the locals of all activations lie** (docs/x86/calls.md §2.1, stage E4). The stack's locals are numbered through, the oldest activation's first,
//! and local `i` has stretch `f + i` of `ef_begin`'s 2^20 addresses to itself, `f` the number of objects before the first local. So a call always finds
//! room for its locals (`thm_locals`), a loop that makes a local anew each time around uses the same stretch again (`thm_live`), and a return gives the
//! callee's stretches back (`thm_gone`). Heap blocks lie elsewhere (`eff_abi::mir_at`).
#[cfg(verus_keep_ghost)]
use crate::ef_begin::{small, BASE, MOST, SLOT};
#[cfg(verus_keep_ghost)]
use crate::ef_mem::*;
#[cfg(verus_keep_ghost)]
use crate::ef_leaf::whole_objs;
#[cfg(verus_keep_ghost)]
use crate::eff_abi::*;
use crate::eff_abi::{Known, Lie};
use crate::state::MState;
use ctmir::mir::{Body, InstanceKind, MirCrate};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff::{blank, kill, kill_all, mshape, new_obj, room, Er, OKind, Obj, Uk};
use ctmir::sem_eff::{Cfg, EEnv, EFr, EOut, Mem, Pl, St, AB, EV, PV};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ev::{get, loc_pl, set};
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_leaf::leaf_of;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_run::{call, enter, init_bytes, muts_of, new_locals, panics, param_bytes, params, ret, stop};
use ctmir::sem_eff_run::Tgt;
#[cfg(verus_keep_ghost)]
use ctmir::sem_eff_ty::szal;
#[cfg(verus_keep_ghost)]
use ctmir::sem_heap::{apart, BShape};
use vstd::prelude::*;

verus! {

/// Object `o` lies in stretch `q`.
pub open spec fn in_slot(o: Obj, q: nat) -> bool { BASE + q * SLOT <= o.addr && o.addr + o.size <= BASE + q * SLOT + SLOT }

/// Object `k` is local `i` of `all`, in its stretch.
pub open spec fn is_local(mem: Mem, f: nat, all: Seq<nat>, k: nat, i: int) -> bool { 0 <= i < all.len() && all[i] == k && in_slot(mem.objs[k as int], (f + i) as nat) }

/// No object is that of two locals.
#[verifier::opaque]
pub open spec fn once(all: Seq<nat>) -> bool { forall|i: int, j: int| 0 <= i < j < all.len() ==> #[trigger] all[i] != #[trigger] all[j] }

proof fn lemma_once_push(all: Seq<nat>, k: nat)
    requires once(all), forall|i: int| 0 <= i < all.len() ==> #[trigger] all[i] < k,
    ensures once(all.push(k)),
{
    reveal(once);
}

proof fn lemma_once_set(all: Seq<nat>, i: int, k: nat)
    requires once(all), 0 <= i < all.len(), forall|i: int| 0 <= i < all.len() ==> #[trigger] all[i] < k,
    ensures once(all.update(i, k)),
{
    reveal(once);
}

pub proof fn lemma_once_less(all: Seq<nat>, locs: Seq<nat>)
    requires once(all + locs),
    ensures once(all),
{
    reveal(once);
    assert forall|i: int, j: int| 0 <= i < j < all.len() implies #[trigger] all[i] != #[trigger] all[j] by { assert((all + locs)[i] == all[i] && (all + locs)[j] == all[j]); }
}

/// Where a local is among them all.
proof fn lemma_local_in(stk: Seq<EFr>, i: int, n: int) -> (j: int)
    requires 0 <= i < stk.len(), 0 <= n < stk[i].locs.len(),
    ensures 0 <= j < locs_of(stk).len(), locs_of(stk)[j] == stk[i].locs[n],
    decreases stk.len(),
{
    if i == stk.len() - 1 { locs_of(stk.drop_last()).len() as int + n } else { lemma_local_in(stk.drop_last(), i, n) }
}

/// **A local of another activation is another object.**
pub proof fn lemma_locals_two(stk: Seq<EFr>, i: int, n: int, k: int, m: int)
    requires once(locs_of(stk)), 0 <= i <= k < stk.len(), 0 <= n < stk[i].locs.len(), 0 <= m < stk[k].locs.len(), i != k || n != m,
    ensures stk[i].locs[n] != stk[k].locs[m],
    decreases stk.len(),
{
    let (low, top) = (locs_of(stk.drop_last()), stk.last().locs);
    if k == stk.len() - 1 {
        assert((low + top)[low.len() + m] == top[m]);
        if i < k {
            let j = lemma_local_in(stk.drop_last(), i, n);
            assert((low + top)[j] == low[j]);
            assert(low[j] != top[m]) by { reveal(once); assert(j < low.len() + m); }
        } else {
            assert((low + top)[low.len() + n] == top[n]);
            assert(top[n] != top[m]) by { reveal(once); if n < m { assert(low.len() + n < low.len() + m); } else { assert(low.len() + m < low.len() + n); } }
        }
    } else {
        lemma_once_less(low, top);
        lemma_locals_two(stk.drop_last(), i, n, k, m);
    }
}

/// Where every live object that is no block of the allocator lies: one of the first `f`, in its own stretch or below all; any other is one of the locals
/// `all`, in that local's stretch. The memory is `firm`.
pub open spec fn laid(mem: Mem, l: Lie, f: nat, all: Seq<nat>) -> bool {
    &&& once(all) && f <= mem.objs.len() && f + all.len() <= MOST && forall|k: nat| #[trigger] is_block(mem, l, k) ==> l.heap
    &&& forall|i: int| 0 <= i < all.len() ==> f <= (#[trigger] all[i]) < mem.objs.len() && mem.objs[all[i] as int].kind is Stack
    &&& forall|k: nat| k < mem.objs.len() && (#[trigger] mem.objs[k as int]).live && !is_block(mem, l, k) ==>
        if k < f { in_slot(mem.objs[k as int], k) || mem.objs[k as int].addr + mem.objs[k as int].size <= BASE } else { exists|i: int| #[trigger] is_local(mem, f, all, k, i) }
    &&& firm(mem)
}

/// Every object is `hale`.
#[verifier::opaque]
pub open spec fn firm(mem: Mem) -> bool { forall|k: int| 0 <= k < mem.objs.len() ==> hale(#[trigger] mem.objs[k]) }

/// A live object, and a local dead or not, has an address, and ends where addresses do at the latest. A local is aligned and may be written.
pub open spec fn hale(o: Obj) -> bool {
    &&& o.live || o.kind is Stack ==> 0 < o.addr && o.addr + o.size <= u64::MAX
    &&& o.kind is Stack ==> o.align > 0 && o.addr % o.align == 0 && o.wr
}

/// The memories are related, and MIR's is laid out so.
pub open spec fn rel(kn: Known, mem: Mem, l: Lie, s: MState, f: nat, all: Seq<nat>) -> bool { mem_rep(kn, mem, l, s) && whole_objs(mem) && laid(mem, l, f, all) }

/// Pointers keep their words.
pub open spec fn words_kept(kn: Known, mem: Mem, l: Lie, mem2: Mem, l2: Lie) -> bool {
    forall|p: PV, y: nat| #[trigger] ptr_rep(kn, mem, l, p, y) ==> ptr_rep(kn, mem2, l2, p, y)
}

/// The address in stretch `q` that is `r` modulo 4096.
pub open spec fn addr_in(q: nat, r: nat) -> nat { BASE + q * SLOT + r }

// ---- arithmetic ----

pub proof fn lemma_slot_end(q: nat)
    requires q < MOST,
    ensures q * SLOT + SLOT <= 0x1000_0000_0000_0000,
{
    assert(q * SLOT + SLOT <= MOST * SLOT) by (nonlinear_arith) requires q + 1 <= MOST;
    assert(MOST * SLOT == 0x1000_0000_0000_0000) by (compute);
}

pub proof fn lemma_slots_apart(o: Obj, q: nat, u: Obj, p: nat)
    requires in_slot(o, q), in_slot(u, p), p != q,
    ensures apart(o.addr, o.size, u.addr, u.size),
{
    if p < q { assert(p * SLOT + SLOT <= q * SLOT) by (nonlinear_arith) requires p + 1 <= q; } else { assert(q * SLOT + SLOT <= p * SLOT) by (nonlinear_arith) requires q + 1 <= p; }
}

/// The address is aligned, and modulo a page it is the one asked for.
pub proof fn lemma_addr(q: nat, r: nat, n: nat, al: nat)
    requires small(n, al), r < 4096, r % al == 0,
    ensures addr_in(q, r) % al == 0, addr_in(q, r) % 4096 == r, addr_in(q, r) > 0, r + n <= SLOT,
{
    let (a, c) = (addr_in(q, r) as int, 0x2000_0000_0000int + q * 0x100);
    let (al, r) = (al as int, r as int);
    assert(a == 4096 * c + r);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(4096int, al);
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(r, al);
    assert(a == al * (4096int / al * c + r / al)) by (nonlinear_arith) requires a == 4096 * c + r, 4096 == al * (4096int / al), r == al * (r / al);
    vstd::arithmetic::div_mod::lemma_mod_multiples_basic(4096int / al * c + r / al, al);
    assert((4096int / al * c + r / al) * al == al * (4096int / al * c + r / al)) by (nonlinear_arith);
}

// ---- room ----

/// Everything but the blocks lies below them.
pub proof fn lemma_laid_low(mem: Mem, l: Lie, f: nat, all: Seq<nat>)
    requires laid(mem, l, f, all),
    ensures low(mem, l, heap_base()),
{
    assert forall|k: nat| k < mem.objs.len() && (#[trigger] mem.objs[k as int]).live && !is_block(mem, l, k) implies mem.objs[k as int].addr + mem.objs[k as int].size <= heap_base() by {
        if k < f { lemma_slot_end(k); } else { let i = choose|i: int| #[trigger] is_local(mem, f, all, k, i); lemma_slot_end((f + i) as nat); }
    }
}

/// A stretch that no live object uses has room.
proof fn lemma_room_in(kn: Known, mem: Mem, l: Lie, s: MState, f: nat, all: Seq<nat>, q: nat, r: nat, n: nat, al: nat)
    requires
        mem_rep(kn, mem, l, s), laid(mem, l, f, all), f <= q < MOST, small(n, al), r < 4096, r % al == 0,
        q < f + all.len() ==> !mem.objs[all[q - f] as int].live,
    ensures room(mem, addr_in(q, r), n, al),
{
    hide(is_block);
    let x = addr_in(q, r);
    lemma_addr(q, r, n, al);
    lemma_slot_end(q);
    let u = Obj { addr: x, size: n, align: al, live: true, kind: OKind::Stack, wr: true, bytes: seq![] };
    assert forall|k: int| 0 <= k < mem.objs.len() && (#[trigger] mem.objs[k]).live && mem.objs[k].size > 0 && n > 0 implies apart(x, n, mem.objs[k].addr, mem.objs[k].size) by {
        let o = mem.objs[k];
        if is_block(mem, l, k as nat) { crate::ef_room::lemma_block_high(kn, mem, l, s, k as nat); }
        else if k < f { if in_slot(o, k as nat) { lemma_slots_apart(u, q, o, k as nat); } }
        else { let i = choose|i: int| #[trigger] is_local(mem, f, all, k as nat, i); lemma_slots_apart(u, q, o, (f + i) as nat); }
    }
}

// ---- a call ----

/// Every local of `b` has a size for which a stretch is enough.
pub open spec fn locals_fit(m: MirCrate, b: Body) -> bool { forall|x: int| 0 <= x < b.locals@.len() ==> (szal(m, (#[trigger] b.locals@[x]).ty) matches Some((n, al)) && small(n, al)) }

/// `r` gives each local of `b` the place in a page that it is to have.
pub open spec fn places_fit(m: MirCrate, b: Body, r: spec_fn(nat) -> nat) -> bool {
    forall|x: nat| x < b.locals@.len() ==> #[trigger] r(x) < 4096 && r(x) % szal(m, b.locals@[x as int].ty)->Some_0.1 == 0
}

/// `e` places the next objects in the stretches from `q` on.
pub open spec fn puts(e: EEnv, len: nat, q: nat, r: spec_fn(nat) -> nat, n: nat) -> bool {
    forall|sh: Seq<BShape>, z: nat, al: nat| len <= sh.len() < len + n ==> #[trigger] (e.stack)(sh, z, al) == Some(addr_in((q + (sh.len() - len)) as nat, r((sh.len() - len) as nat)))
}

/// Local `x` as a call begins it.
pub open spec fn local_at(m: MirCrate, b: Body, args: Seq<Seq<AB>>, q: nat, r: spec_fn(nat) -> nat, x: nat) -> Obj {
    let (z, al) = szal(m, b.locals@[x as int].ty)->Some_0;
    Obj { addr: addr_in(q + x, r(x)), size: z, align: al, live: true, kind: OKind::Stack, wr: true, bytes: init_bytes(args, x, z) }
}

/// The numbers of `n` new objects.
pub open spec fn next(len: nat, n: nat) -> Seq<nat> { Seq::new(n, |x: int| len + x as nat) }

/// One more object, in the first free stretch.
proof fn lemma_laid_push(mem: Mem, l: Lie, f: nat, all: Seq<nat>, mem2: Mem, o: Obj)
    requires laid(mem, l, f, all), mem2.objs == mem.objs.push(o), f + all.len() < MOST, o.kind is Stack, hale(o), in_slot(o, f + all.len()),
    ensures laid(mem2, l, f, all.push(mem.objs.len())),
{
    lemma_once_push(all, mem.objs.len());
    lemma_slot_end(f + all.len());
    assert(firm(mem2)) by { reveal(firm); assert forall|k: int| 0 <= k < mem2.objs.len() implies hale(#[trigger] mem2.objs[k]) by { if k < mem.objs.len() { assert(hale(mem.objs[k])); } } }
    let (z, all2) = (mem.objs.len(), all.push(mem.objs.len()));
    assert forall|k: nat| #[trigger] is_block(mem2, l, k) implies l.heap by { assert(is_block(mem, l, k)); }
    assert forall|i: int| 0 <= i < all2.len() implies f <= (#[trigger] all2[i]) < mem2.objs.len() && mem2.objs[all2[i] as int].kind is Stack by { if i < all.len() { assert(all2[i] == all[i]); } }
    assert forall|k: nat| k < mem2.objs.len() && (#[trigger] mem2.objs[k as int]).live && !is_block(mem2, l, k) implies
        if k < f { in_slot(mem2.objs[k as int], k) || mem2.objs[k as int].addr + mem2.objs[k as int].size <= BASE } else { exists|i: int| #[trigger] is_local(mem2, f, all2, k, i) } by {
        if k == z { assert(is_local(mem2, f, all2, k, all.len() as int)); } else {
            assert(mem2.objs[k as int] == mem.objs[k as int] && !is_block(mem, l, k));
            if k >= f { let i = choose|i: int| #[trigger] is_local(mem, f, all, k, i); assert(is_local(mem2, f, all2, k, i)); }
        }
    }
}

/// **The locals of a call.** They find room in the next stretches, are private, and nothing that was there changes. No value fits a local of another size: that
/// call is undefined.
pub proof fn thm_locals(kn: Known, mem: Mem, l: Lie, s: MState, f: nat, all: Seq<nat>, m: MirCrate, e: EEnv, b: Body, args: Seq<Seq<AB>>, r: spec_fn(nat) -> nat, n: nat)
    requires
        rel(kn, mem, l, s, f, all), locals_fit(m, b), places_fit(m, b, r), n <= b.locals@.len(), f + all.len() + b.locals@.len() <= MOST,
        puts(e, mem.objs.len(), f + all.len(), r, n),
    ensures
        match new_locals(m, e, mem, b, args, n) {
            Ok((mem2, locs)) => {
                &&& locs == next(mem.objs.len(), n) && rel(kn, mem2, l, s, f, all + locs) && words_kept(kn, mem, l, mem2, l)
                &&& mem2.objs.len() == mem.objs.len() + n && mem2.log == mem.log && mem2.maps == mem.maps
                &&& forall|k: int| 0 <= k < mem.objs.len() ==> #[trigger] mem2.objs[k] == mem.objs[k]
                &&& forall|x: nat| x < n ==> mem2.objs[(mem.objs.len() + x) as int] == #[trigger] local_at(m, b, args, f + all.len(), r, x)
                &&& forall|x: nat| x < n ==> #[trigger] private(mem2, l, mem.objs.len() + x)
            },
            Err(x) => x == Er::Ub(Uk::Abi),
        },
    decreases n,
{
    hide(mem_rep);
    hide(ptr_rep);
    hide(laid);
    hide(in_slot);
    hide(small);
    if n == 0 {
        assert(next(mem.objs.len(), 0) =~= seq![]);
        assert(all + Seq::<nat>::empty() =~= all);
    } else {
        let k = (n - 1) as nat;
        assert(puts(e, mem.objs.len(), f + all.len(), r, k));
        thm_locals(kn, mem, l, s, f, all, m, e, b, args, r, k);
        if let Ok((m1, ls)) = new_locals(m, e, mem, b, args, k) {
            lemma_one_local(kn, m1, l, s, f, all + ls, m, e, b, args, r, k, mem.objs.len(), f + all.len());
            assert(next(mem.objs.len(), n) =~= ls.push(m1.objs.len()));
            assert(all + ls.push(m1.objs.len()) =~= (all + ls).push(m1.objs.len()));
            if let Ok((mem2, locs)) = new_locals(m, e, mem, b, args, n) { lemma_locals_more(l, m, b, args, f + all.len(), r, mem.objs.len(), k, m1, mem2); }
        }
    }
}

proof fn lemma_locals_more(l: Lie, m: MirCrate, b: Body, args: Seq<Seq<AB>>, q: nat, r: spec_fn(nat) -> nat, len: nat, k: nat, m1: Mem, mem2: Mem)
    requires
        m1.objs.len() == len + k, mem2.objs.len() == len + k + 1, forall|i: int| 0 <= i < len + k ==> #[trigger] mem2.objs[i] == m1.objs[i],
        forall|x: nat| x < k ==> m1.objs[(len + x) as int] == #[trigger] local_at(m, b, args, q, r, x), mem2.objs[(len + k) as int] == local_at(m, b, args, q, r, k),
        forall|x: nat| x < k ==> #[trigger] private(m1, l, len + x), private(mem2, l, len + k),
    ensures
        forall|x: nat| x < k + 1 ==> mem2.objs[(len + x) as int] == #[trigger] local_at(m, b, args, q, r, x),
        forall|x: nat| x < k + 1 ==> #[trigger] private(mem2, l, len + x),
{
    hide(local_at);
    assert forall|x: nat| x < k + 1 implies #[trigger] private(mem2, l, len + x) by { if x < k { assert(private(m1, l, len + x)); assert(mem2.objs[(len + x) as int] == m1.objs[(len + x) as int]); } }
    assert forall|x: nat| x < k + 1 implies mem2.objs[(len + x) as int] == #[trigger] local_at(m, b, args, q, r, x) by { if x < k { assert(mem2.objs[(len + x) as int] == m1.objs[(len + x) as int]); } }
}

/// Local `k`, after those before it: `len` objects were there before the call, and `q` is its first stretch.
proof fn lemma_one_local(kn: Known, m1: Mem, l: Lie, s: MState, f: nat, all: Seq<nat>, m: MirCrate, e: EEnv, b: Body, args: Seq<Seq<AB>>, r: spec_fn(nat) -> nat, k: nat, len: nat, q: nat)
    requires
        rel(kn, m1, l, s, f, all), locals_fit(m, b), places_fit(m, b, r), k < b.locals@.len(), f + all.len() < MOST, m1.objs.len() == len + k, f + all.len() == q + k,
        puts(e, len, q, r, k + 1),
    ensures ({
        let (z, al) = szal(m, b.locals@[k as int].ty)->Some_0;
        let (bs, o) = (init_bytes(args, k, z), local_at(m, b, args, q, r, k));
        let g = new_obj(m1, (e.stack)(mshape(m1), z, al), z, al, OKind::Stack, bs);
        szal(m, b.locals@[k as int].ty) is Some && (bs.len() == z ==> g is Ok && ({
            let (id, mem2) = g->Ok_0;
            &&& id == m1.objs.len() && mem2 == (Mem { objs: m1.objs.push(o), ..m1 }) && rel(kn, mem2, l, s, f, all.push(id)) && words_kept(kn, m1, l, mem2, l)
            &&& private(mem2, l, id) && forall|j: nat| #[trigger] private(m1, l, j) ==> private(mem2, l, j)
        }))
    }),
{
    hide(mem_rep);
    hide(ptr_rep);
    hide(laid);
    let (z, al) = szal(m, b.locals@[k as int].ty)->Some_0;
    let (bs, o) = (init_bytes(args, k, z), local_at(m, b, args, q, r, k));
    assert(mshape(m1).len() == len + k);
    assert((e.stack)(mshape(m1), z, al) == Some(addr_in(q + k, r(k))));
    if bs.len() == z {
        lemma_room_in(kn, m1, l, s, f, all, q + k, r(k), z, al);
        thm_local(kn, m1, l, s, addr_in(q + k, r(k)), z, al, bs);
        lemma_addr(q + k, r(k), z, al);
        let mem2 = Mem { objs: m1.objs.push(o), ..m1 };
        lemma_laid_push(m1, l, f, all, mem2, o);
        assert forall|j: nat| #[trigger] private(m1, l, j) implies private(mem2, l, j) by { assert(mem2.objs[j as int] == m1.objs[j as int]); }
    }
}

// ---- a return, and the marks of storage ----

/// Objects die: what is left lies as it did.
proof fn lemma_laid_less(mem: Mem, l: Lie, f: nat, all: Seq<nat>, mem2: Mem)
    requires
        laid(mem, l, f, all), mem2.objs.len() == mem.objs.len(),
        forall|k: int| 0 <= k < mem.objs.len() ==> { let (o, u) = (mem.objs[k], #[trigger] mem2.objs[k]); u.addr == o.addr && u.size == o.size && u.kind == o.kind && u.align == o.align && u.wr == o.wr && (u.live ==> o.live) },
    ensures laid(mem2, l, f, all),
{
    assert(firm(mem2)) by { reveal(firm); assert forall|k: int| 0 <= k < mem2.objs.len() implies hale(#[trigger] mem2.objs[k]) by { if k < mem.objs.len() { assert(hale(mem.objs[k])); } } }
    assert forall|k: nat| #[trigger] is_block(mem2, l, k) implies l.heap by { assert(is_block(mem, l, k)); }
    assert forall|k: nat| k < mem2.objs.len() && (#[trigger] mem2.objs[k as int]).live && !is_block(mem2, l, k) implies
        if k < f { in_slot(mem2.objs[k as int], k) || mem2.objs[k as int].addr + mem2.objs[k as int].size <= BASE } else { exists|i: int| #[trigger] is_local(mem2, f, all, k, i) } by {
        assert(mem.objs[k as int].live && !is_block(mem, l, k));
        if k >= f { let i = choose|i: int| #[trigger] is_local(mem, f, all, k, i); assert(is_local(mem2, f, all, k, i)); }
    }
}

/// Each of the first `n` of `ids` is dead.
proof fn lemma_dead(mem: Mem, ids: Seq<nat>, n: nat)
    requires n <= ids.len(),
    ensures
        kill_all(mem, ids, n).objs.len() == mem.objs.len(), forall|k: int| 0 <= k < mem.objs.len() && !mem.objs[k].live ==> !(#[trigger] kill_all(mem, ids, n).objs[k]).live,
        forall|i: int| 0 <= i < n && ids[i] < mem.objs.len() ==> !kill_all(mem, ids, n).objs[#[trigger] ids[i] as int].live,
    decreases n,
{
    if n > 0 { lemma_dead(mem, ids, (n - 1) as nat); }
}

/// The last stretches are free again once their locals are dead.
proof fn lemma_laid_pop(mem: Mem, l: Lie, f: nat, all: Seq<nat>, locs: Seq<nat>)
    requires laid(mem, l, f, all + locs), forall|i: int| 0 <= i < locs.len() ==> !mem.objs[#[trigger] locs[i] as int].live,
    ensures laid(mem, l, f, all),
{
    let both = all + locs;
    lemma_once_less(all, locs);
    assert forall|i: int| 0 <= i < all.len() implies f <= (#[trigger] all[i]) < mem.objs.len() && mem.objs[all[i] as int].kind is Stack by { assert(both[i] == all[i]); }
    assert forall|k: nat| k < mem.objs.len() && (#[trigger] mem.objs[k as int]).live && !is_block(mem, l, k) && k >= f implies exists|i: int| #[trigger] is_local(mem, f, all, k, i) by {
        let i = choose|i: int| #[trigger] is_local(mem, f, both, k, i);
        if i >= all.len() { assert(both[i] == locs[i - all.len()]); } else { assert(is_local(mem, f, all, k, i)); }
    }
}

/// **A return**: the locals `locs` of the last activation die, and their stretches are the next call's.
pub proof fn thm_gone(kn: Known, mem: Mem, l: Lie, s: MState, f: nat, all: Seq<nat>, locs: Seq<nat>)
    requires rel(kn, mem, l, s, f, all + locs),
    ensures ({
        let mem2 = kill_all(mem, locs, locs.len());
        &&& rel(kn, mem2, l, s, f, all) && words_kept(kn, mem, l, mem2, l) && mem2.objs.len() == mem.objs.len()
        &&& forall|k: int| 0 <= k < mem.objs.len() ==> (#[trigger] mem2.objs[k]) == (Obj { live: mem2.objs[k].live, ..mem.objs[k] })
    }),
{
    hide(mem_rep);
    hide(ptr_rep);
    hide(low);
    let mem2 = kill_all(mem, locs, locs.len());
    assert forall|i: int| 0 <= i < locs.len() implies (#[trigger] locs[i]) < mem.objs.len() && mem.objs[locs[i] as int].kind is Stack by { assert((all + locs)[all.len() + i] == locs[i]); }
    thm_kill_all(kn, mem, l, s, locs, locs.len());
    lemma_dead(mem, locs, locs.len());
    lemma_dead_less(mem, locs, locs.len());
    lemma_laid_less(mem, l, f, all + locs, mem2);
    lemma_laid_pop(mem2, l, f, all, locs);
}

/// Killing makes nothing live.
proof fn lemma_dead_less(mem: Mem, ids: Seq<nat>, n: nat)
    requires n <= ids.len(),
    ensures kill_all(mem, ids, n).objs.len() == mem.objs.len(), forall|k: int| 0 <= k < mem.objs.len() && (#[trigger] kill_all(mem, ids, n).objs[k]).live ==> mem.objs[k].live,
    decreases n,
{
    if n > 0 { lemma_dead_less(mem, ids, (n - 1) as nat); }
}

/// **`StorageDead`** of local `i`.
pub proof fn thm_dead(kn: Known, mem: Mem, l: Lie, s: MState, f: nat, all: Seq<nat>, i: int)
    requires rel(kn, mem, l, s, f, all), 0 <= i < all.len(),
    ensures rel(kn, kill(mem, all[i]), l, s, f, all), words_kept(kn, mem, l, kill(mem, all[i]), l),
{
    hide(mem_rep);
    hide(ptr_rep);
    hide(low);
    assert(mem.objs[all[i] as int].kind is Stack);
    thm_kill(kn, mem, l, s, all[i]);
    lemma_laid_less(mem, l, f, all, kill(mem, all[i]));
}

/// Local `i` is another object now, in the same stretch.
proof fn lemma_laid_again(mem: Mem, l: Lie, f: nat, all: Seq<nat>, mem2: Mem, o: Obj, i: int)
    requires laid(mem, l, f, all), 0 <= i < all.len(), !mem.objs[all[i] as int].live, mem2.objs == mem.objs.push(o), o.kind is Stack, hale(o), in_slot(o, (f + i) as nat),
    ensures laid(mem2, l, f, all.update(i, mem.objs.len())),
{
    lemma_once_set(all, i, mem.objs.len());
    lemma_slot_end((f + i) as nat);
    assert(firm(mem2)) by { reveal(firm); assert forall|k: int| 0 <= k < mem2.objs.len() implies hale(#[trigger] mem2.objs[k]) by { if k < mem.objs.len() { assert(hale(mem.objs[k])); } } }
    let (z, all2) = (mem.objs.len(), all.update(i, mem.objs.len()));
    assert forall|k: nat| #[trigger] is_block(mem2, l, k) implies l.heap by { assert(is_block(mem, l, k)); }
    assert forall|j: int| 0 <= j < all2.len() implies f <= (#[trigger] all2[j]) < mem2.objs.len() && mem2.objs[all2[j] as int].kind is Stack by { if j != i { assert(all2[j] == all[j]); } }
    assert forall|k: nat| k < mem2.objs.len() && (#[trigger] mem2.objs[k as int]).live && !is_block(mem2, l, k) implies
        if k < f { in_slot(mem2.objs[k as int], k) || mem2.objs[k as int].addr + mem2.objs[k as int].size <= BASE } else { exists|j: int| #[trigger] is_local(mem2, f, all2, k, j) } by {
        if k == z { assert(is_local(mem2, f, all2, k, i)); } else {
            assert(mem2.objs[k as int] == mem.objs[k as int] && !is_block(mem, l, k));
            if k >= f { let j = choose|j: int| #[trigger] is_local(mem, f, all, k, j); assert(j != i); assert(is_local(mem2, f, all2, k, j)); }
        }
    }
}

/// **`StorageLive`** of local `i`, of `n` bytes: the old object dies, and the new one, uninitialised and private, takes its stretch, at `r` modulo a page.
pub proof fn thm_live(kn: Known, mem: Mem, l: Lie, s: MState, f: nat, all: Seq<nat>, i: int, r: nat, n: nat, al: nat)
    requires rel(kn, mem, l, s, f, all), 0 <= i < all.len(), small(n, al), r < 4096, r % al == 0,
    ensures ({
        let (m0, a) = (kill(mem, all[i]), addr_in((f + i) as nat, r));
        let g = new_obj(m0, Some(a), n, al, OKind::Stack, blank(n));
        g is Ok && ({
            let (id, mem2) = g->Ok_0;
            &&& id == mem.objs.len() && mem2.objs == m0.objs.push(Obj { addr: a, size: n, align: al, live: true, kind: OKind::Stack, wr: true, bytes: blank(n) })
            &&& rel(kn, mem2, l, s, f, all.update(i, id)) && words_kept(kn, mem, l, mem2, l) && private(mem2, l, id)
        })
    }),
{
    hide(mem_rep);
    hide(ptr_rep);
    hide(low);
    hide(room);
    let (m0, a) = (kill(mem, all[i]), addr_in((f + i) as nat, r));
    let o = Obj { addr: a, size: n, align: al, live: true, kind: OKind::Stack, wr: true, bytes: blank(n) };
    thm_dead(kn, mem, l, s, f, all, i);
    lemma_room_in(kn, m0, l, s, f, all, (f + i) as nat, r, n, al);
    thm_local(kn, m0, l, s, a, n, al, blank(n));
    lemma_addr((f + i) as nat, r, n, al);
    lemma_laid_again(m0, l, f, all, Mem { objs: m0.objs.push(o), ..m0 }, o, i);
}

// ---- what else changes memory ----

/// **Everything else keeps the layout**: writes, and blocks that come and go. `l2`: an object that is a block is one from then on until it dies.
pub proof fn thm_laid(mem: Mem, l: Lie, f: nat, all: Seq<nat>, mem2: Mem, l2: Lie)
    requires
        laid(mem, l, f, all), mem2.objs.len() >= mem.objs.len(),
        forall|k: int| 0 <= k < mem.objs.len() ==> { let (o, u) = (mem.objs[k], #[trigger] mem2.objs[k]); u.addr == o.addr && u.size == o.size && u.kind == o.kind && u.align == o.align && u.wr == o.wr && (u.live ==> o.live) },
        forall|k: nat| k < mem.objs.len() && #[trigger] is_block(mem, l, k) && mem2.objs[k as int].live ==> is_block(mem2, l2, k),
        forall|k: nat| mem.objs.len() <= k < mem2.objs.len() && (#[trigger] mem2.objs[k as int]).live ==> is_block(mem2, l2, k), forall|k: nat| #[trigger] is_block(mem2, l2, k) ==> l2.heap,
        forall|k: int| mem.objs.len() <= k < mem2.objs.len() ==> hale(#[trigger] mem2.objs[k]),
    ensures laid(mem2, l2, f, all),
{
    assert(firm(mem2)) by { reveal(firm); assert forall|k: int| 0 <= k < mem2.objs.len() implies hale(#[trigger] mem2.objs[k]) by { if k < mem.objs.len() { assert(hale(mem.objs[k])); } } }
    assert forall|k: nat| k < mem2.objs.len() && (#[trigger] mem2.objs[k as int]).live && !is_block(mem2, l2, k) implies
        if k < f { in_slot(mem2.objs[k as int], k) || mem2.objs[k as int].addr + mem2.objs[k as int].size <= BASE } else { exists|i: int| #[trigger] is_local(mem2, f, all, k, i) } by {
        assert(k < mem.objs.len() && mem.objs[k as int].live && !is_block(mem, l, k));
        if k >= f { let i = choose|i: int| #[trigger] is_local(mem, f, all, k, i); assert(is_local(mem2, f, all, k, i)); }
    }
}

// ---- the steps of the MIR semantics ----

/// The locals of all activations, the oldest one's first.
pub open spec fn locs_of(stk: Seq<EFr>) -> Seq<nat>
    decreases stk.len(),
{
    if stk.len() == 0 { seq![] } else { locs_of(stk.drop_last()) + stk.last().locs }
}

/// The locals while the last activation runs as `fr`: statements give it new ones.
pub open spec fn locs_at(stk: Seq<EFr>, fr: EFr) -> Seq<nat> { locs_of(stk.drop_last()) + fr.locs }

/// The bytes a call begins its parameters with, if the arguments fit the parameters.
pub open spec fn call_bytes(m: MirCrate, b: Body, vs: Seq<EV>) -> Option<Seq<Seq<AB>>> {
    match params(m, b, vs) {
        Ok(ps) => if ps.len() == b.arg_count && b.arg_count < b.locals@.len() { match param_bytes(m, b, ps, ps.len()) { Ok(a) => Some(a), Err(_) => None } } else { None },
        Err(_) => None,
    }
}

/// `mem2` is `mem` with the locals of a call of `b`.
pub open spec fn entered(m: MirCrate, b: Body, mem: Mem, l: Lie, args: Seq<Seq<AB>>, q: nat, r: spec_fn(nat) -> nat, mem2: Mem) -> bool {
    let len = mem.objs.len();
    &&& mem2.objs.len() == len + b.locals@.len() && mem2.log == mem.log && mem2.maps == mem.maps
    &&& forall|k: int| 0 <= k < len ==> #[trigger] mem2.objs[k] == mem.objs[k]
    &&& forall|x: nat| x < b.locals@.len() ==> mem2.objs[(len + x) as int] == #[trigger] local_at(m, b, args, q, r, x)
    &&& forall|x: nat| x < b.locals@.len() ==> #[trigger] private(mem2, l, len + x)
}

/// **A call of a function with a body.** `fr`: the caller's activation, on whose locals `rel` counts. If the arguments fit the parameters, the callee's
/// activation is on the stack; otherwise the call is undefined, or an argument is no value of its type.
pub proof fn thm_call(kn: Known, mem: Mem, l: Lie, s: MState, f: nat, m: MirCrate, e: EEnv, c: Cfg, fr: EFr, t: Tgt, dest: Option<Pl>, next_bb: Option<nat>, b: Body, r: spec_fn(nat) -> nat)
    requires
        c.stk.len() > 0, rel(kn, mem, l, s, f, locs_at(c.stk, fr)), !e.strict,
        t.j < m.insts@.len(), ({
            let x = m.insts@[t.j as int];
            &&& (x.kind is Item || x.kind is Shim) && x.body == Some(b) && leaf_of(x) is None && !(panics(x) && next_bb is None)
        }),
        locals_fit(m, b), places_fit(m, b, r), f + locs_at(c.stk, fr).len() + b.locals@.len() <= MOST,
        puts(e, mem.objs.len(), f + locs_at(c.stk, fr).len(), r, b.locals@.len()),
        call_bytes(m, b, t.vs) is Some,
    ensures
        match call(m, e, c, mem, fr, t, dest, next_bb) {
            St::Go(c2) => {
                let f1 = EFr { inst: t.j, bb: 0, locs: next(mem.objs.len(), b.locals@.len()), muts: muts_of(m, b, params(m, b, t.vs)->Ok_0), dest, next: next_bb };
                &&& c2.stk == c.stk.update(c.stk.len() - 1, fr).push(f1) && c2.io == c.io && rel(kn, c2.mem, l, s, f, locs_of(c2.stk)) && words_kept(kn, mem, l, c2.mem, l)
                &&& entered(m, b, mem, l, call_bytes(m, b, t.vs)->Some_0, f + locs_at(c.stk, fr).len(), r, c2.mem)
            },
            St::Halt(o) => o == EOut::Stop(Er::Ub(Uk::Abi), c.io),
        },
{
    hide(rel);
    hide(new_locals);
    hide(call);
    hide(leaf_of);
    hide(panics);
    hide(words_kept);
    hide(private);
    hide(local_at);
    let n = b.locals@.len();
    ctmir::sem_eff_jump::lemma_call_body(m, e, c, mem, fr, t, dest, next_bb, b, call_bytes(m, b, t.vs)->Some_0);
    thm_locals(kn, mem, l, s, f, locs_at(c.stk, fr), m, e, b, call_bytes(m, b, t.vs)->Some_0, r, n);
    if let St::Go(c2) = call(m, e, c, mem, fr, t, dest, next_bb) {
        let below = c.stk.update(c.stk.len() - 1, fr);
        assert(c2.stk.drop_last() =~= below);
        assert(below.drop_last() =~= c.stk.drop_last());
        assert(locs_of(below) == locs_at(c.stk, fr));
    }
}

/// Memory once the last activation's locals are dead.
pub open spec fn left(mem: Mem, fr: EFr) -> Mem { kill_all(mem, fr.locs, fr.locs.len()) }

/// **A return to a caller.** What is left is one write, of the result to where the caller wants it: `thm_store` or `thm_private` says what that does.
pub proof fn thm_ret(kn: Known, mem: Mem, l: Lie, s: MState, f: nat, m: MirCrate, e: EEnv, c: Cfg, b: Body, fr: EFr)
    requires c.stk.len() > 1, rel(kn, mem, l, s, f, locs_at(c.stk, fr)), !e.strict,
    ensures
        rel(kn, left(mem, fr), l, s, f, locs_of(c.stk.drop_last())), words_kept(kn, mem, l, left(mem, fr), l), left(mem, fr).objs.len() == mem.objs.len(),
        forall|k: int| 0 <= k < mem.objs.len() ==> (#[trigger] left(mem, fr).objs[k]) == (Obj { live: left(mem, fr).objs[k].live, ..mem.objs[k] }),
        loc_pl(b, mem, fr, 0) matches Ok(p0) ==> (get(m, e, mem, p0) matches Ok(v) ==> {
            let below = c.stk.drop_last();
            let w = match fr.dest { Some(d) => set(m, e, left(mem, fr), d, v.bs), None => Ok(left(mem, fr)) };
            fr.next is Some && (fr.dest matches Some(d) ==> d.ty == b.locals@[0].ty) ==> ret(m, e, c, b, mem, fr) == match w {
                Ok(m2) => St::Go(Cfg { mem: m2, stk: below.update(below.len() - 1, EFr { bb: fr.next->Some_0, ..below.last() }), io: c.io }),
                Err(x) => stop(c, x),
            }
        }),
{
    hide(mem_rep);
    hide(laid);
    hide(words_kept);
    hide(get);
    hide(set);
    thm_gone(kn, mem, l, s, f, locs_of(c.stk.drop_last()), fr.locs);
}

} // verus!
