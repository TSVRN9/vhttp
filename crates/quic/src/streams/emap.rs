//! The stream map (9b4 OD4, scaffold QS-1): the entries on a `byteq::avl` tree keyed by stream id, viewed as the
//! sequence of entries in id order. Lookups, swaps, inserts and removals cost O(log n), the tree's height being at most
//! `map_ht()` for `max_entries()` entries.
// Keys and values bound for the proofs only (a popped key, a matched value) are unused in a plain `cargo build`.
#![allow(unused_variables)]
use super::*;
use crate::avl;
use crate::avl::slab::*;
#[allow(unused_imports)]
use vstd::resource::Loc;
// Used only in ghost code, which a plain `cargo build` erases.
#[allow(unused_imports)]
use vstd::arithmetic::power2::*;

verus! {

/// The fewest entries an avl tree of height `h` holds: `N(h) = N(h-1) + N(h-2) + 1`.
pub open spec fn min_nodes(h: nat) -> nat
    decreases h,
{
    if h == 0 {
        0
    } else if h == 1 {
        1
    } else {
        min_nodes((h - 1) as nat) + min_nodes((h - 2) as nat) + 1
    }
}

proof fn lemma_min_nodes_mono(a: nat, b: nat)
    requires
        a <= b,
    ensures
        min_nodes(a) <= min_nodes(b),
    decreases b,
{
    if a < b {
        lemma_min_nodes_mono(a, (b - 1) as nat);
    }
}

/// An avl tree of height `h` holds at least `min_nodes(h)` entries.
pub proof fn lemma_min_nodes<V>(t: avl::Tree<V>)
    requires
        avl::wf(t),
    ensures
        avl::seq(t).len() >= min_nodes(avl::ht(t)),
    decreases t,
{
    if let Some(b) = t {
        let (l, r) = (b.left, b.right);
        assert(avl::wf(l) && avl::wf(r));
        assert(avl::seq(t).len() == avl::seq(l).len() + 1 + avl::seq(r).len());
        lemma_min_nodes(l);
        lemma_min_nodes(r);
        let h = avl::ht(t);
        if h >= 2 {
            if avl::ht(l) >= avl::ht(r) {
                lemma_min_nodes_mono((h - 2) as nat, avl::ht(r));
            } else {
                lemma_min_nodes_mono((h - 2) as nat, avl::ht(l));
            }
        }
    }
}

/// The map's height bound: 10, since `min_nodes(11)` = 232 exceeds `max_entries()` = 111.
pub open spec fn map_ht() -> nat {
    10
}

/// A tree of at most `max_entries()` entries is at most `map_ht()` high.
pub proof fn lemma_map_ht<V>(t: avl::Tree<V>)
    requires
        avl::wf(t),
        avl::seq(t).len() <= max_entries(),
    ensures
        avl::ht(t) <= map_ht(),
{
    lemma_min_nodes(t);
    assert(max_entries() == 111) by (compute_only);
    assert(min_nodes(11) == 232) by (compute_only);
    if avl::ht(t) > 10 {
        lemma_min_nodes_mono(11, avl::ht(t));
    }
}


// ---- The map ----

/// The entries, keyed by stream id, and their count.
pub(super) struct EntryMap {
    /// The entries' cells, `ENTRY_CELLS` of them, reserved when the map is made.
    es: Slab<Entry>,
    t: Root<Entry>,
    n: usize,
    /// Σ of the entries' send reservations (`val(e, 9)`, `Streams::tx_held`), kept so `send_room` is O(1).
    held: u64,
    /// ruling POLLC-R1: the ids of the entries owing a control frame (`pend::ent_ctl`), kept exact by every swap,
    /// insert and removal (`ix_ok`).
    ctl: Root<()>,
    /// The ids of the entries owing STREAM data whatever the credit (`pend::ent_own`).
    own: Root<()>,
    /// The ids of the entries with new STREAM bytes within their own credit (`pend::ent_dat`).
    dat: Root<()>,
    /// The three sets' cells, one per entry each.
    ix: Slab<()>,
}

/// The cells reserved for the entries: `max_entries()`.
pub(super) const ENTRY_CELLS: u32 = 111;

/// The cells reserved for the pending sets.
pub(super) const IX_CELLS: u32 = 3 * ENTRY_CELLS;

/// `em_new`: the two slabs' reservation.
pub open spec fn c_emap_new() -> nat {
    c_slab_new(111) + c_slab_new(333)
}

/// `Streams::new`: the entry map's reservation.
pub open spec fn c_streams_new() -> nat {
    c_emap_new()
}

/// An entry's sending part, if any, is well formed and has the application streams' queue capacity.
pub(super) open spec fn ent_ok(e: Entry) -> bool {
    e.send matches Some(p) ==> p.wf() && p.cap_spec() == STREAM_SEND_CAP as nat
}

/// The most one entry reserves: two full queues' (`SendStream::lemma_res_le`).
pub(super) open spec fn res_max() -> nat {
    2 * res_of(byteq::queue::MAX_QUEUE as nat)
}

/// An entry's reservation (`val(e, 9)`). O(1).
pub(super) fn ent_res(e: &Entry) -> (r: u64)
    requires
        ent_ok(*e),
    ensures
        r == val(*e, 9),
{
    match &e.send {
        Some(p) => p.reserved(),
        None => 0,
    }
}

/// Reservations of well-formed entries: each within `res_max()` and the sum, the sum within `len · res_max()`.
proof fn lemma_sum9(s: Seq<Entry>)
    requires
        forall|k: int| 0 <= k < s.len() ==> ent_ok(#[trigger] s[k]),
    ensures
        0 <= sum(s, 9) <= s.len() * res_max(),
        forall|k: int| 0 <= k < s.len() ==> 0 <= #[trigger] val(s[k], 9) <= res_max(),
        forall|k: int| 0 <= k < s.len() ==> val(#[trigger] s[k], 9) <= sum(s, 9),
    decreases s.len(),
{
    assert forall|k: int| 0 <= k < s.len() implies 0 <= #[trigger] val(s[k], 9) <= res_max() by {
        if let Some(p) = s[k].send {
            p.lemma_res_le();
        }
    }
    if s.len() > 0 {
        let t = s.drop_last();
        assert forall|k: int| 0 <= k < t.len() implies ent_ok(#[trigger] t[k]) by {
            assert(t[k] == s[k]);
        }
        lemma_sum9(t);
        assert(val(s.last(), 9) == val(s[s.len() - 1], 9));
        assert forall|k: int| 0 <= k < s.len() implies val(#[trigger] s[k], 9) <= sum(s, 9) by {
            if k < t.len() {
                assert(t[k] == s[k]);
                assert(val(t[k], 9) <= sum(t, 9));
            }
        }
        assert(t.len() * res_max() + res_max() == s.len() * res_max()) by (nonlinear_arith)
            requires
                s.len() == t.len() + 1,
        ;
    }
}

/// The held sum after entry `i` of `v` becomes `e`: within a `u64`, every entry still well formed.
proof fn lemma_upd_held(v: Seq<Entry>, i: int, e: Entry, h: int)
    requires
        forall|k: int| 0 <= k < v.len() ==> ent_ok(#[trigger] v[k]),
        ent_ok(e),
        0 <= i < v.len() <= max_entries(),
        h == sum(v, 9),
    ensures
        forall|k: int| 0 <= k < v.len() ==> ent_ok(#[trigger] v.update(i, e)[k]),
        val(v[i], 9) <= h,
        sum(v.update(i, e), 9) == h - val(v[i], 9) + val(e, 9),
        sum(v.update(i, e), 9) <= u64::MAX,
{
    lemma_sum9(v);
    lemma_sum_update(v, i, e, 9);
    let w = v.update(i, e);
    assert forall|k: int| 0 <= k < v.len() implies ent_ok(#[trigger] w[k]) by {
        if k != i {
            assert(w[k] == v[k]);
        }
    }
    lemma_sum9(w);
    lemma_res_max(v.len());
}

/// `max_entries() + 1` reservations fit a `u64`.
proof fn lemma_res_max(n: nat)
    requires
        n <= max_entries() + 1,
    ensures
        n * res_max() <= u64::MAX,
{
    assert(res_max() == 3_221_225_472) by (compute_only);
    assert(max_entries() == 111) by (compute_only);
    assert(n * res_max() <= 112 * 3_221_225_472) by (nonlinear_arith)
        requires
            n <= 112,
            res_max() == 3_221_225_472,
    ;
}

/// The held sum after inserting `e` at `r`: within a `u64`, every entry still well formed.
proof fn lemma_ins_held(v: Seq<Entry>, r: int, e: Entry, h: int)
    requires
        forall|k: int| 0 <= k < v.len() ==> ent_ok(#[trigger] v[k]),
        ent_ok(e),
        0 <= r <= v.len() <= max_entries(),
        h == sum(v, 9),
    ensures
        forall|k: int| 0 <= k < v.len() + 1 ==> ent_ok(#[trigger] v.insert(r, e)[k]),
        sum(v.insert(r, e), 9) == h + val(e, 9),
        sum(v.insert(r, e), 9) <= u64::MAX,
{
    lemma_sum_insert(v, r, e, 9);
    lemma_ins_idx(v, r, e);
    let w = v.insert(r, e);
    assert forall|k: int| 0 <= k < v.len() + 1 implies ent_ok(#[trigger] w[k]) by {
        if k < r {
            assert(w[k] == v[k]);
        } else if k > r {
            assert(w[k] == v[k - 1]);
        }
    }
    lemma_sum9(w);
    lemma_res_max(w.len());
}

/// The held sum after removing entry `i`: every entry left well formed.
proof fn lemma_rm_held(v: Seq<Entry>, i: int, h: int)
    requires
        forall|k: int| 0 <= k < v.len() ==> ent_ok(#[trigger] v[k]),
        0 <= i < v.len(),
        h == sum(v, 9),
    ensures
        forall|k: int| 0 <= k < v.len() - 1 ==> ent_ok(#[trigger] v.remove(i)[k]),
        val(v[i], 9) <= h,
        sum(v.remove(i), 9) == h - val(v[i], 9),
{
    lemma_sum9(v);
    lemma_sum_remove(v, i, 9);
    let w = v.remove(i);
    assert forall|k: int| 0 <= k < v.len() - 1 implies ent_ok(#[trigger] w[k]) by {
        if k < i {
            assert(w[k] == v[k]);
        } else {
            assert(w[k] == v[k + 1]);
        }
    }
}

/// A descent's cost at height `h` within the map's.
pub(super) proof fn lemma_hc(c: nat, h: int)
    requires
        0 <= h <= map_ht(),
    ensures
        c * (h + 1) <= c * emap_ht1(),
{
    assert(c * (h + 1) <= c * (map_ht() + 1)) by (nonlinear_arith)
        requires
            0 <= h <= map_ht(),
    ;
}

/// A join's cost at the taller of two heights within the map's.
pub(super) proof fn lemma_hc2(c: nat, ha: int, hb: int)
    requires
        0 <= ha <= map_ht(),
        0 <= hb <= map_ht(),
    ensures
        c * (vstd::math::max(ha, hb) + 1) <= c * emap_ht1(),
{
    lemma_hc(c, vstd::math::max(ha, hb));
}

/// `c_rm()` as its three descents.
pub(super) proof fn lemma_rm_sum()
    ensures
        avl::c_split6() * emap_ht1() + avl::c_pop() * emap_ht1() + avl::c_join2() * emap_ht1() == c_rm(),
{
    assert(avl::c_split6() * emap_ht1() + avl::c_pop() * emap_ht1() + avl::c_join2() * emap_ht1() == c_rm())
        by (compute_only);
}

/// A removal's `pop_min` of the upper half: the entry, then keys above it, all below `a`'s.
proof fn lemma_rm_pop(a: avl::Tree<Entry>, b: avl::Tree<Entry>, b2: avl::Tree<Entry>, k2: u64, v: Entry, k: u64)
    requires
        avl::keys_lt(a, k),
        avl::keys_ge(b, k),
        seq![(k2, v)] + avl::seq(b2) == avl::seq(b),
    ensures
        avl::seq(b) == seq![(k2, v)] + avl::seq(b2),
        avl::seq(b)[0] == (k2, v),
        forall|x: int, y: int|
            0 <= x < avl::seq(a).len() && 0 <= y < avl::seq(b2).len() ==> #[trigger] avl::seq(a)[x].0
                < #[trigger] avl::seq(b2)[y].0,
{
    assert forall|j: int| 0 <= j < avl::seq(b2).len() implies #[trigger] avl::seq(b2)[j].0 >= k by {
        assert(avl::seq(b)[j + 1] == avl::seq(b2)[j]);
    }
    avl::lemma_join2_order(a, b2, k);
}

impl View for EntryMap {
    type V = Seq<Entry>;

    /// The entries in id order.
    closed spec fn view(&self) -> Seq<Entry> {
        avl::seq(self.t.tree()).map_values(|p: (u64, Entry)| p.1)
    }
}

/// A map lookup's or swap's descent (at most `map_ht()` levels), and a swap's three updates of the pending index (ruling POLLC-R1:
/// an insert or a removal in each set, `pend::c_ixu`).
pub open spec fn c_swap() -> nat {
    emap_ht1() + 3 * c_rm()
}

/// A dead map's swap (`em_swap_dead`): its descent only, the pending index being drained, not kept.
pub open spec fn c_swap_d() -> nat {
    emap_ht1()
}

/// `map_ht() + 1`: the most nodes one descent visits, its empty child included.
pub open spec fn emap_ht1() -> nat {
    map_ht() + 1
}

/// An insert: `split` at the new id, then `join` of the halves around it.
pub open spec fn c_ins() -> nat {
    (avl::c_split6() + avl::c_join()) * emap_ht1()
}

/// A removal: `split` at the id, `pop_min` of the upper half, `join2` of the rest.
pub open spec fn c_rm() -> nat {
    (avl::c_split6() + avl::c_pop() + avl::c_join2()) * emap_ht1()
}

/// The root's removal (`DeadStreams::reap`): `join2` of its subtrees, and a key popped from each pending set (so each
/// holds at most one key per entry left, ruling POLLC-R1).
pub open spec fn c_rm_root() -> nat {
    (avl::c_join2() + 3 * avl::c_pop()) * emap_ht1()
}

impl EntryMap {
    /// avl's search tree, its count, and each entry under its own id.
    pub(super) closed spec fn wf(&self) -> bool {
        &&& self.wf_core()
        &&& self.ix_ok()
        &&& self.ix_mem()
    }

    /// The pending sets sit in `ix`'s cells, and nothing else does.
    closed spec fn ix_mem(&self) -> bool {
        &&& self.ix.wf()
        &&& self.ix.cap() == IX_CELLS
        &&& self.ctl.on(self.ix.id())
        &&& self.own.on(self.ix.id())
        &&& self.dat.on(self.ix.id())
        &&& self.ix.used() == avl::seq(self.ctl.tree()).len() + avl::seq(self.own.tree()).len() + avl::seq(
            self.dat.tree(),
        ).len()
    }

    /// ruling POLLC-R1: the pending sets hold exactly the due entries' ids.
    pub(super) closed spec fn ix_ok(&self) -> bool {
        &&& ix_exact(self@, self.ctl.tree(), 0)
        &&& ix_exact(self@, self.own.tree(), 1)
        &&& ix_exact(self@, self.dat.tree(), 2)
    }

    /// A dead map (`DeadStreams`): the pending sets no longer kept, each within one key per entry so the removals drain
    /// them.
    pub(super) closed spec fn wf_dead(&self) -> bool {
        &&& self.wf_core()
        &&& self.ix_mem()
        &&& avl::wf(self.ctl.tree())
        &&& avl::wf(self.own.tree())
        &&& avl::wf(self.dat.tree())
        &&& avl::seq(self.ctl.tree()).len() <= self.n
        &&& avl::seq(self.own.tree()).len() <= self.n
        &&& avl::seq(self.dat.tree()).len() <= self.n
    }

    /// The pending sets (empty tree when `None`).
    pub(super) closed spec fn ctl_set(&self) -> avl::Tree<()> {
        self.ctl.tree()
    }

    pub(super) closed spec fn own_set(&self) -> avl::Tree<()> {
        self.own.tree()
    }

    pub(super) closed spec fn dat_set(&self) -> avl::Tree<()> {
        self.dat.tree()
    }

    /// Set `kind` (`pend::ent_due`).
    pub(super) open spec fn ix_set_of(&self, kind: int) -> avl::Tree<()> {
        if kind == 0 {
            self.ctl_set()
        } else if kind == 1 {
            self.own_set()
        } else {
            self.dat_set()
        }
    }

    /// The pending sets are exact, each key an entry's id.
    pub(super) proof fn lemma_ix(&self)
        requires
            self.wf(),
        ensures
            ix_exact(self@, self.ctl_set(), 0),
            ix_exact(self@, self.own_set(), 1),
            ix_exact(self@, self.dat_set(), 2),
            forall|kind: int| ix_exact(self@, #[trigger] self.ix_set_of(kind), kind),
    {
    }

    /// The least id at least `c` in set `kind` (0 `ent_ctl`, 1 `ent_own`, 2 `ent_dat`): one descent.
    pub(super) fn em_ge_b(&self, kind: u8, c: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: Option<u64>)
        requires
            self.wf(),
            self@.len() <= max_entries(),
            old(bud).n() >= emap_ht1(),
        ensures
            r is None ==> forall|x: u64| #[trigger] avl::has_key(self.ix_set_of(kind as int), x) ==> x < c,
            r matches Some(k) ==> avl::has_key(self.ix_set_of(kind as int), k) && c <= k && forall|x: u64|
                #[trigger] avl::has_key(self.ix_set_of(kind as int), x) && c <= x ==> k <= x,
            old(bud).n() - final(bud).n() <= emap_ht1(),
    {
        proof {
            self.lemma_ix_ht();
            assert(max_entries() == 111) by (compute_only);
        }
        if kind == 0 {
            ix_ge(&self.ix, &self.ctl, c, Tracked(bud))
        } else if kind == 1 {
            ix_ge(&self.ix, &self.own, c, Tracked(bud))
        } else {
            ix_ge(&self.ix, &self.dat, c, Tracked(bud))
        }
    }

    /// The entries sit in `es`'s cells, and nothing else does.
    closed spec fn es_ok(&self) -> bool {
        &&& self.es.wf()
        &&& self.es.cap() == ENTRY_CELLS
        &&& self.es.used() == self.n
        &&& self.t.on(self.es.id())
    }

    /// avl's search tree, its count, each entry under its own id, and the held sum.
    closed spec fn wf_core(&self) -> bool {
        &&& self.es_ok()
        &&& avl::wf(self.t.tree())
        &&& self.n == avl::seq(self.t.tree()).len()
        &&& forall|i: int| 0 <= i < avl::seq(self.t.tree()).len() ==> (#[trigger] avl::seq(self.t.tree())[i]).0 == avl::seq(
            self.t.tree(),
        )[i].1.id
        &&& forall|i: int| 0 <= i < self@.len() ==> ent_ok(#[trigger] self@[i])
        &&& self.held as int == sum(self@, 9)
    }

    /// The rank of the root's entry (`reap`'s, O(1) to reach).
    pub(super) closed spec fn root_rank(&self) -> int {
        match self.t.tree() {
            Some(b) => avl::seq(b.left).len() as int,
            None => 0,
        }
    }

    /// The count kept in exec.
    pub(super) closed spec fn n_spec(&self) -> nat {
        self.n as nat
    }

    /// The ids strictly increase, and the count is the entries'.
    pub(super) proof fn lemma_wf(&self)
        requires
            self.wf() || self.wf_dead(),
        ensures
            forall|i: int, j: int| #![trigger self@[i], self@[j]] 0 <= i < j < self@.len() ==> self@[i].id < self@[j].id,
            self.n_spec() == self@.len(),
            forall|k: int| 0 <= k < self@.len() ==> ent_ok(#[trigger] self@[k]),
    {
        avl::lemma_wf_sorted(self.t.tree());
        let s = avl::seq(self.t.tree());
        assert forall|i: int, j: int| #![trigger self@[i], self@[j]] 0 <= i < j < self@.len() implies self@[i].id
            < self@[j].id by {
            assert(s[i].0 == s[i].1.id && s[j].0 == s[j].1.id);
            assert(s[i].0 < s[j].0);
        }
    }

    /// The map's height bound.
    proof fn lemma_ht(&self)
        requires
            self.wf_core(),
            self@.len() <= max_entries(),
        ensures
            avl::ht(self.t.tree()) <= map_ht(),
            avl::seq(self.t.tree()).len() + 1 < pow2(63),
    {
        lemma_map_ht(self.t.tree());
        lemma2_to64();
        lemma2_to64_rest();
        assert(max_entries() == 111) by (compute_only);
    }

    /// The pending sets' heights within the map's (each holds at most one key per entry).
    proof fn lemma_ix_ht(&self)
        requires
            self.wf(),
            self@.len() <= max_entries(),
        ensures
            avl::seq(self.ctl.tree()).len() <= self@.len(),
            avl::seq(self.own.tree()).len() <= self@.len(),
            avl::seq(self.dat.tree()).len() <= self@.len(),
    {
        self.lemma_wf();
        lemma_ix_len(self@, self.ctl.tree(), 0);
        lemma_ix_len(self@, self.own.tree(), 1);
        lemma_ix_len(self@, self.dat.tree(), 2);
    }

    /// A live map leaves Open whole (`Streams::into_dead`).
    pub(super) proof fn lemma_to_dead(&self)
        requires
            self.wf(),
            self@.len() <= max_entries(),
        ensures
            self.wf_dead(),
    {
        self.lemma_ix_ht();
    }

    /// No entry; every cell the map will ever hold is reserved here.
    pub(super) fn em_new(Tracked(bud): Tracked<&mut Budget>) -> (r: EntryMap)
        requires
            old(bud).n() >= c_emap_new(),
        ensures
            old(bud).n() - final(bud).n() <= c_emap_new(),
            r.wf(),
            r@ == Seq::<Entry>::empty(),
    {
        let es = Slab::new(ENTRY_CELLS, Tracked(bud));
        let ix = Slab::new(IX_CELLS, Tracked(bud));
        let r = EntryMap {
            es,
            t: Root::empty(),
            n: 0,
            held: 0,
            ctl: Root::empty(),
            own: Root::empty(),
            dat: Root::empty(),
            ix,
        };
        proof {
            assert(r@ =~= Seq::<Entry>::empty());
            assert(avl::seq(r.ctl.tree()) =~= Seq::<(u64, ())>::empty());
        }
        r
    }

    /// How many entries. O(1).
    pub(super) fn em_len(&self) -> (r: usize)
        ensures
            r == self.n_spec(),
            self.wf() || self.wf_dead() ==> r == self@.len(),
    {
        self.n
    }

    /// Σ of the entries' send reservations (`Streams::tx_held`). O(1).
    pub(super) fn em_held(&self) -> (r: u64)
        requires
            self.wf(),
        ensures
            r == sum(self@, 9),
    {
        self.held
    }

    /// A dead map's swap: the tree only (the pending sets drain at removals, `em_remove_root`).
    pub(super) fn em_swap_dead(&mut self, k: u64, Ghost(i): Ghost<usize>, e: &mut Entry, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf_dead(),
            old(self)@.len() <= max_entries(),
            i < old(self)@.len(),
            old(self)@[i as int].id == k,
            old(e).id == k,
            ent_ok(*old(e)),
            old(bud).n() >= c_swap_d(),
        ensures
            final(self).wf_dead(),
            final(self).ctl_set() == old(self).ctl_set(),
            final(self).own_set() == old(self).own_set(),
            final(self).dat_set() == old(self).dat_set(),
            final(self)@ == old(self)@.update(i as int, *old(e)),
            *final(e) == old(self)@[i as int],
            ent_ok(*final(e)),
            final(self).root_rank() == old(self).root_rank(),
            old(bud).n() - final(bud).n() <= c_swap_d(),
    {
        proof {
            self.lemma_ht();
        }
        let ghost s0 = avl::seq(self.t.tree());
        let ghost e0 = *e;
        let ghost v0 = self@;
        let r_in = ent_res(e);
        self.es.swap_b(&mut self.t, k, e, Ghost(i as int), Tracked(bud));
        proof {
            assert(*e == v0[i as int]);
            lemma_upd_held(v0, i as int, e0, self.held as int);
        }
        let r_out = ent_res(e);
        self.held = self.held - r_out + r_in;
        proof {
            let s1 = avl::seq(self.t.tree());
            assert(s1 == s0.update(i as int, (k, e0)));
            assert forall|j: int| 0 <= j < s1.len() implies (#[trigger] s1[j]).0 == s1[j].1.id by {
                if j != i {
                    assert(s1[j] == s0[j]);
                }
            }
            assert(self@ =~= old(self)@.update(i as int, e0));
        }
    }

    /// The facts `em_insert` and `em_remove` share: the map split at `k` (absent from `b` but at its front).
    proof fn lemma_split_at(s0: Seq<(u64, Entry)>, a: avl::Tree<Entry>, b: avl::Tree<Entry>, k: u64)
        requires
            avl::sorted(s0),
            avl::seq(a) + avl::seq(b) == s0,
            avl::keys_lt(a, k),
            avl::keys_ge(b, k),
        ensures
            forall|j: int| 0 <= j < avl::seq(a).len() ==> #[trigger] s0[j] == avl::seq(a)[j],
            forall|j: int| 0 <= j < avl::seq(b).len() ==> #[trigger] s0[avl::seq(a).len() + j] == avl::seq(b)[j],
            forall|j: int| 0 <= j < s0.len() ==> ((#[trigger] s0[j]).0 < k <==> j < avl::seq(a).len()),
    {
        let na = avl::seq(a).len() as int;
        assert forall|j: int| 0 <= j < avl::seq(a).len() implies #[trigger] s0[j] == avl::seq(a)[j] by {}
        assert forall|j: int| 0 <= j < avl::seq(b).len() implies #[trigger] s0[na + j] == avl::seq(b)[j] by {}
        assert forall|j: int| 0 <= j < s0.len() implies ((#[trigger] s0[j]).0 < k <==> j < na) by {
            if j < na {
                assert(s0[j] == avl::seq(a)[j]);
            } else {
                assert(s0[j] == avl::seq(b)[j - na]);
            }
        }
    }

    /// `em_insert`'s view: the halves around the new entry, each entry under its id.
    proof fn lemma_insert_view(m0: EntryMap, m1: EntryMap, a: Seq<(u64, Entry)>, b: Seq<(u64, Entry)>, e: Entry)
        requires
            m0.wf_core(),
            m0@.len() <= max_entries(),
            avl::wf(m1.t.tree()),
            m1.es_ok(),
            m1.n == m0.n + 1,
            ent_ok(e),
            m1.held as int == sum(m0@, 9) + val(e, 9),
            avl::seq(m0.t.tree()) == a + b,
            avl::seq(m1.t.tree()) == a + seq![(e.id, e)] + b,
        ensures
            m1.wf_core(),
            m1@ == m0@.insert(a.len() as int, e),
    {
        let (s0, s1) = (avl::seq(m0.t.tree()), avl::seq(m1.t.tree()));
        let na = a.len() as int;
        assert(s1 =~= s0.insert(na, (e.id, e)));
        assert forall|j: int| 0 <= j < s1.len() implies (#[trigger] s1[j]).0 == s1[j].1.id by {
            if j < na {
                assert(s1[j] == s0[j]);
            } else if j > na {
                assert(s1[j] == s0[j - 1]);
            }
        }
        assert(m1@ =~= m0@.insert(na, e));
        assert(m0@.len() == s0.len());
        lemma_ins_held(m0@, na, e, sum(m0@, 9));
    }

    /// A removal's view: the halves around the removed entry, each entry under its id, the held sum less its
    /// reservation.
    proof fn lemma_remove_view(m0: EntryMap, m1: EntryMap, a: Seq<(u64, Entry)>, b: Seq<(u64, Entry)>, x: u64, v: Entry)
        requires
            m0.wf_core(),
            avl::wf(m1.t.tree()),
            m1.es_ok(),
            m1.n == m0.n - 1,
            avl::seq(m0.t.tree()) == a + seq![(x, v)] + b,
            avl::seq(m1.t.tree()) == a + b,
            m1.held as int == m0.held - val(v, 9),
        ensures
            m1.wf_core(),
            m1@ == m0@.remove(a.len() as int),
            v == m0@[a.len() as int],
    {
        let (s0, s1) = (avl::seq(m0.t.tree()), avl::seq(m1.t.tree()));
        let na = a.len() as int;
        assert(s0[na] == (x, v));
        assert(s1 =~= s0.remove(na));
        assert forall|j: int| 0 <= j < s1.len() implies (#[trigger] s1[j]).0 == s1[j].1.id by {
            if j < na {
                assert(s1[j] == s0[j]);
            } else {
                assert(s1[j] == s0[j + 1]);
            }
        }
        assert(m1@ =~= m0@.remove(na));
        lemma_rm_held(m0@, na, m0.held as int);
    }

    /// The root's id and rank (`DeadStreams::reap` works the root: O(1) to reach, O(log n) to remove).
    pub(super) fn em_root(&self) -> (r: (u64, Ghost<usize>))
        requires
            self.wf_dead(),
            self@.len() > 0,
        ensures
            r.1@ == self.root_rank(),
            r.1@ < self@.len(),
            self@[r.1@ as int].id == r.0,
    {
        proof {
            avl::lemma_seq_node(self.t.tree());
        }
        let k = self.es.root_key(&self.t);
        proof {
            let s = avl::seq(self.t.tree());
            let b = self.t.tree()->0;
            let nl = avl::seq(b.left).len() as int;
            assert(s[nl] == (b.key, b.val));
        }
        (k, Ghost(self.root_rank() as usize))
    }

}


// ---- The budget forms (FD-7, T17-template.md): `NAME_b` is `NAME` with its ghost cost ticked on `bud`.
impl EntryMap {
    /// Whether stream `k` has an entry, and its rank if so: one descent and a compare.
    pub(super) fn em_find(&self, k: u64, Tracked(bud): Tracked<&mut Budget>) -> (r: (bool, Ghost<usize>))
        requires
            self.wf(),
            self@.len() <= max_entries(),
            old(bud).n() >= c_find(),
        ensures
            r.0 == has_id(self@, k),
            r.0 ==> r.1@ < self@.len() && self@[r.1@ as int].id == k,
            old(bud).n() - final(bud).n() <= c_find(),
    {
        proof {
            self.lemma_ht();
            self.lemma_wf();
            assert(avl::c_get() * (avl::ht(self.t.tree()) + 1) <= c_find() - 1) by (nonlinear_arith)
                requires
                    avl::ht(self.t.tree()) <= map_ht(),
                    c_find() == avl::c_get() * (map_ht() + 1) + 1,
                    avl::c_get() == 1,
            ;
        }
        tick(Tracked(bud), 1);
        let g = self.es.get_le_b(&self.t, k, Tracked(bud));
        let s = Ghost(avl::seq(self.t.tree()));
        match g {
            Some((key, v)) => {
                let ghost i = choose|i: int| #[trigger] avl::last_le(s@, k, i, key, *v);
                if key == k {
                    proof {
                        assert(self@[i].id == k);
                    }
                    (true, Ghost(i as usize))
                } else {
                    proof {
                        assert forall|j: int| 0 <= j < self@.len() implies (#[trigger] self@[j]).id != k by {
                            assert(self@[j].id == s@[j].0);
                            if j < i {
                                assert(s@[j].0 < s@[i].0);
                            }
                        }
                    }
                    (false, Ghost(0))
                }
            },
            None => {
                proof {
                    assert forall|j: int| 0 <= j < self@.len() implies (#[trigger] self@[j]).id != k by {
                        assert(self@[j].id == s@[j].0);
                        assert(s@[j].0 > k);
                    }
                }
                (false, Ghost(0))
            },
        }
    }

    pub(super) fn em_get_b<'a>(&'a self, k: u64, Ghost(i): Ghost<usize>, Tracked(bud): Tracked<&mut Budget>) -> (r: &'a Entry)
        requires
            self.wf(),
            self@.len() <= max_entries(),
            i < self@.len(),
            self@[i as int].id == k,
            old(bud).n() >= c_swap(),
        ensures
            *r == self@[i as int],
            old(bud).n() - final(bud).n() <= c_swap(),
    {
        proof {
            self.lemma_ht();
            avl::lemma_wf_sorted(self.t.tree());
        }
        let g = self.es.get_le_b(&self.t, k, Tracked(bud));
        let ghost s = avl::seq(self.t.tree());
        proof {
            assert(s[i as int].0 == k);
            if g is None {
                assert(s[i as int].0 > k);
            }
        }
        let (key, v) = g.unwrap();
        proof {
            let j = choose|j: int| #[trigger] avl::last_le(s, k, j, key, *v);
            if j < i {
                assert(s[i as int].0 > k);
            } else if j > i {
                assert(s[i as int].0 < s[j].0);
            }
        }
        v
    }

    /// Swaps the `i`-th entry, stream `k`'s, with `*e`, another of stream `k`: one descent.
    pub(super) fn em_swap(&mut self, k: u64, Ghost(i): Ghost<usize>, e: &mut Entry, Tracked(bud): Tracked<&mut Budget>)
        requires
            old(self).wf(),
            old(self)@.len() <= max_entries(),
            i < old(self)@.len(),
            old(self)@[i as int].id == k,
            old(e).id == k,
            ent_ok(*old(e)),
            old(bud).n() >= c_swap(),
        ensures
            final(self).wf(),
            final(self)@ == old(self)@.update(i as int, *old(e)),
            *final(e) == old(self)@[i as int],
            ent_ok(*final(e)),
            final(self).root_rank() == old(self).root_rank(),
            old(bud).n() - final(bud).n() <= c_swap(),
    {
        proof {
            self.lemma_ht();
            self.lemma_ix_ht();
            self.lemma_wf();
        }
        proof {
            // Each set that lacks the entry's id has a cell to spare.
            assert(max_entries() == 111) by (compute_only);
            if !avl::has_key(self.ctl.tree(), k) {
                lemma_ix_room(self@, self.ctl.tree(), i as int, 0);
            }
            if !avl::has_key(self.own.tree(), k) {
                lemma_ix_room(self@, self.own.tree(), i as int, 1);
            }
            if !avl::has_key(self.dat.tree(), k) {
                lemma_ix_room(self@, self.dat.tree(), i as int, 2);
            }
        }
        let ghost s0 = avl::seq(self.t.tree());
        let ghost e0 = *e;
        let ghost v0 = self@;
        let ghost (x0, z0, y0) = (self.ctl.tree(), self.own.tree(), self.dat.tree());
        let ghost b0 = bud.n();
        let r_in = ent_res(e);
        let (nc, no, nd) = ent_bits(e);
        self.es.swap_b(&mut self.t, k, e, Ghost(i as int), Tracked(bud));
        proof {
            assert(*e == v0[i as int]);
            lemma_upd_held(v0, i as int, e0, self.held as int);
            assert(b0 - bud.n() <= emap_ht1());
        }
        let r_out = ent_res(e);
        self.held = self.held - r_out + r_in;
        // ruling POLLC-R1: the pending sets follow the entry.
        let (oc, oo, od) = ent_bits(e);
        ix_set(&mut self.ix, &mut self.ctl, k, oc, nc, Tracked(bud));
        ix_set(&mut self.ix, &mut self.own, k, oo, no, Tracked(bud));
        ix_set(&mut self.ix, &mut self.dat, k, od, nd, Tracked(bud));
        proof {
            let s1 = avl::seq(self.t.tree());
            assert(s1 == s0.update(i as int, (k, e0)));
            assert forall|j: int| 0 <= j < s1.len() implies (#[trigger] s1[j]).0 == s1[j].1.id by {
                if j != i {
                    assert(s1[j] == s0[j]);
                }
            }
            assert(self@ =~= old(self)@.update(i as int, e0));
            lemma_ix_swap(v0, x0, self.ctl.tree(), i as int, e0, 0);
            lemma_ix_swap(v0, z0, self.own.tree(), i as int, e0, 1);
            lemma_ix_swap(v0, y0, self.dat.tree(), i as int, e0, 2);
        }
    }

    /// Inserts `e`, whose stream has no entry: `split` at its id, then `join` around it. Returns its rank.
    /// Inserts `e`, whose entry is idle (ruling POLLC-R1: the pending sets keep).
    pub(super) fn em_insert(&mut self, e: Entry, Tracked(bud): Tracked<&mut Budget>) -> (r: Ghost<usize>)
        requires
            old(self).wf(),
            old(self)@.len() < max_entries(),
            !has_id(old(self)@, e.id),
            ent_ok(e),
            ent_idle(e),
            old(bud).n() >= c_ins(),
        ensures
            final(self).wf(),
            r@ <= old(self)@.len(),
            final(self)@ == old(self)@.insert(r@ as int, e),
            old(bud).n() - final(bud).n() <= c_ins(),
    {
        let ghost m0 = *self;
        proof {
            assert(max_entries() == 111) by (compute_only);
        }
        let r = self.em_ins_raw(e, Tracked(bud));
        proof {
            lemma_ix_insert(m0@, m0.ctl.tree(), r@ as int, e, 0);
            lemma_ix_insert(m0@, m0.own.tree(), r@ as int, e, 1);
            lemma_ix_insert(m0@, m0.dat.tree(), r@ as int, e, 2);
        }
        r
    }

    /// `em_insert_due` on the Budget API.
    pub(super) fn em_insert_due_b(&mut self, e: Entry, Tracked(bud): Tracked<&mut Budget>) -> (r: Ghost<usize>)
        requires
            old(self).wf(),
            old(self)@.len() < max_entries(),
            !has_id(old(self)@, e.id),
            ent_ok(e),
            old(bud).n() >= c_ins() + 3 * c_ixu(),
        ensures
            final(self).wf(),
            r@ <= old(self)@.len(),
            final(self)@ == old(self)@.insert(r@ as int, e),
            old(bud).n() - final(bud).n() <= c_ins() + 3 * c_ixu(),
    {
        let ghost m0 = *self;
        proof {
            self.lemma_ix_ht();
            assert(max_entries() == 111) by (compute_only);
            if avl::has_key(self.ctl.tree(), e.id) {
                assert(has_id(m0@, e.id));
            }
            if avl::has_key(self.own.tree(), e.id) {
                assert(has_id(m0@, e.id));
            }
            if avl::has_key(self.dat.tree(), e.id) {
                assert(has_id(m0@, e.id));
            }
        }
        let (c, o, d) = ent_bits(&e);
        let k = e.id;
        let r = self.em_ins_raw(e, Tracked(bud));
        ix_set(&mut self.ix, &mut self.ctl, k, false, c, Tracked(bud));
        ix_set(&mut self.ix, &mut self.own, k, false, o, Tracked(bud));
        ix_set(&mut self.ix, &mut self.dat, k, false, d, Tracked(bud));
        proof {
            lemma_ix_insert_due(m0@, m0.ctl.tree(), self.ctl.tree(), r@ as int, e, 0);
            lemma_ix_insert_due(m0@, m0.own.tree(), self.own.tree(), r@ as int, e, 1);
            lemma_ix_insert_due(m0@, m0.dat.tree(), self.dat.tree(), r@ as int, e, 2);
        }
        r
    }

    /// The insert's tree work, the pending sets untouched.
    fn em_ins_raw(&mut self, e: Entry, Tracked(bud): Tracked<&mut Budget>) -> (r: Ghost<usize>)
        requires
            old(self).wf_core(),
            old(self)@.len() < max_entries(),
            !has_id(old(self)@, e.id),
            ent_ok(e),
            old(bud).n() >= c_ins(),
        ensures
            final(self).wf_core(),
            final(self).ix == old(self).ix,
            final(self).ctl == old(self).ctl,
            final(self).own == old(self).own,
            final(self).dat == old(self).dat,
            r@ <= old(self)@.len(),
            final(self)@ == old(self)@.insert(r@ as int, e),
            old(bud).n() - final(bud).n() <= c_ins(),
    {
        proof {
            self.lemma_ht();
            assert(max_entries() == 111) by (compute_only);
            avl::lemma_wf_sorted(self.t.tree());
        }
        let ghost s0 = avl::seq(self.t.tree());
        let ghost t0 = self.t.tree();
        let ghost b0 = bud.n();
        let k = e.id;
        let t = self.t.take();
        proof {
            assert(avl::c_split6() * (avl::ht(t0) + 1) <= avl::c_split6() * emap_ht1()) by (nonlinear_arith)
                requires
                    avl::ht(t0) <= map_ht(),
                    emap_ht1() == map_ht() + 1,
            ;
            assert(avl::c_split6() * emap_ht1() + avl::c_join() * emap_ht1() == c_ins()) by (compute_only);
            assert(avl::c_split6() * emap_ht1() + avl::c_pop() * emap_ht1() + avl::c_join2() * emap_ht1() == c_rm())
                by (compute_only);
            assert(t.tree() == t0);
        }
        let (a, b) = self.es.split_b(t, k, Tracked(bud));
        let ghost na = avl::seq(a.tree()).len() as int;
        proof {
            avl::lemma_split_cost(t0, a.tree(), b.tree(), avl::c_join() * (avl::ht(a.tree()) + avl::ht(b.tree()) + 4 * (avl::ht(t0) + 1)) + avl::c_split() * (avl::ht(t0) + 1));
            Self::lemma_split_at(s0, a.tree(), b.tree(), k);
            assert forall|j: int| 0 <= j < avl::seq(b.tree()).len() implies #[trigger] avl::seq(b.tree())[j].0 > k by {
                assert(s0[na + j] == avl::seq(b.tree())[j]);
                assert(old(self)@[na + j].id == s0[na + j].0);
            }
            assert(avl::c_join() * (vstd::math::abs(avl::ht(a.tree()) - avl::ht(b.tree())) + 1) <= avl::c_join() * emap_ht1())
                by (nonlinear_arith)
                requires
                    avl::ht(a.tree()) <= map_ht(),
                    avl::ht(b.tree()) <= map_ht(),
                    emap_ht1() == map_ht() + 1,
            ;
        }
        let ghost ev = e;
        let re = ent_res(&e);
        proof {
            lemma_ins_held(old(self)@, na, ev, self.held as int);
            lemma_sum_insert(old(self)@, na, ev, 9);
        }
        let t2 = self.es.join_b(a, k, e, b, Tracked(bud));
        self.t = t2;
        self.n = self.n + 1;
        self.held = self.held + re;
        proof {
            Self::lemma_insert_view(*old(self), *self, avl::seq(a.tree()), avl::seq(b.tree()), ev);
        }
        Ghost(na as usize)
    }

    /// Removes the `i`-th entry, stream `k`'s: `split` at `k`, `pop_min` of the upper half (the entry), `join2` of the
    /// rest.
    pub(super) fn em_remove(&mut self, k: u64, Ghost(i): Ghost<usize>, Tracked(bud): Tracked<&mut Budget>) -> (r: Entry)
        requires
            old(self).wf(),
            old(self)@.len() <= max_entries(),
            i < old(self)@.len(),
            old(self)@[i as int].id == k,
            ent_idle(old(self)@[i as int]),
            old(bud).n() >= c_rm(),
        ensures
            final(self).wf(),
            final(self)@ == old(self)@.remove(i as int),
            r == old(self)@[i as int],
            old(bud).n() - final(bud).n() <= c_rm(),
    {
        proof {
            self.lemma_ht();
            avl::lemma_wf_sorted(self.t.tree());
        }
        let ghost s0 = avl::seq(self.t.tree());
        let ghost t0 = self.t.tree();
        let t = self.t.take();
        proof {
            lemma_hc(avl::c_split6(), avl::ht(t0) as int);
            lemma_rm_sum();
            assert(t.tree() == t0);
        }
        let (a, b) = self.es.split_b(t, k, Tracked(bud));
        proof {
            avl::lemma_split_cost(t0, a.tree(), b.tree(), avl::c_join() * (avl::ht(a.tree()) + avl::ht(b.tree()) + 4 * (avl::ht(t0) + 1)) + avl::c_split() * (avl::ht(t0) + 1));
            Self::lemma_rm_split(*old(self), a.tree(), b.tree(), k, i as int);
            lemma_hc(avl::c_pop(), avl::ht(b.tree()) as int);
        }
        let (b2, k2, v) = self.es.pop_min_b(b, Tracked(bud));
        proof {
            lemma_rm_pop(a.tree(), b.tree(), b2.tree(), k2, v, k);
            lemma_hc2(avl::c_join2(), avl::ht(a.tree()) as int, avl::ht(b2.tree()) as int);
        }
        let t2 = self.es.join2_b(a, b2, Tracked(bud));
        self.t = t2;
        self.n = self.n - 1;
        proof {
            assert(s0 =~= avl::seq(a.tree()) + seq![(k2, v)] + avl::seq(b2.tree()));
            lemma_rm_held(old(self)@, i as int, old(self).held as int);
        }
        let rv = ent_res(&v);
        self.held = self.held - rv;
        proof {
            Self::lemma_remove_view(*old(self), *self, avl::seq(a.tree()), avl::seq(b2.tree()), k2, v);
            old(self).lemma_wf();
            lemma_ix_remove(old(self)@, self.ctl.tree(), i as int, 0);
            lemma_ix_remove(old(self)@, self.own.tree(), i as int, 1);
            lemma_ix_remove(old(self)@, self.dat.tree(), i as int, 2);
        }
        v
    }

    /// A removal's `split` at the entry's id: the lower half holds the `i` entries before it, the upper half starts
    /// with it.
    proof fn lemma_rm_split(m0: EntryMap, a: avl::Tree<Entry>, b: avl::Tree<Entry>, k: u64, i: int)
        requires
            m0.wf(),
            0 <= i < m0@.len(),
            m0@[i].id == k,
            avl::seq(a) + avl::seq(b) == avl::seq(m0.t.tree()),
            avl::keys_lt(a, k),
            avl::keys_ge(b, k),
        ensures
            avl::seq(a).len() == i,
            avl::seq(b).len() > 0,
            avl::seq(m0.t.tree())[i] == avl::seq(b)[0],
    {
        let s0 = avl::seq(m0.t.tree());
        avl::lemma_wf_sorted(m0.t.tree());
        Self::lemma_split_at(s0, a, b, k);
        let na = avl::seq(a).len() as int;
        assert(s0[i].0 == k);
        if na < i {
            assert(s0[na].0 < s0[i].0);
        }
        assert(na == i);
    }

    /// Removes the root's entry: `join2` of its subtrees.
    pub(super) fn em_remove_root(&mut self, Tracked(bud): Tracked<&mut Budget>) -> (r: Entry)
        requires
            old(self).wf_dead(),
            old(self)@.len() > 0,
            old(self)@.len() <= max_entries(),
            old(bud).n() >= c_rm_root(),
        ensures
            final(self).wf_dead(),
            final(self)@ == old(self)@.remove(old(self).root_rank()),
            r == old(self)@[old(self).root_rank()],
            old(bud).n() - final(bud).n() <= c_rm_root(),
    {
        proof {
            self.lemma_ht();
            avl::lemma_wf_sorted(self.t.tree());
            avl::lemma_seq_node(self.t.tree());
        }
        let ghost s0 = avl::seq(self.t.tree());
        let ghost t0 = self.t.tree();
        let ghost (l, r, x) = (t0->0.left, t0->0.right, t0->0.key);
        proof {
            assert(avl::wf(l) && avl::wf(r) && avl::keys_lt(l, x) && avl::keys_gt(r, x));
            assert(avl::ht(l) < avl::ht(t0) && avl::ht(r) < avl::ht(t0));
            assert forall|j: int| 0 <= j < avl::seq(r).len() implies #[trigger] avl::seq(r)[j].0 >= x by {}
            avl::lemma_join2_order(l, r, x);
            lemma2_to64();
            lemma2_to64_rest();
            assert(avl::c_join2() * (vstd::math::max(avl::ht(l) as int, avl::ht(r) as int) + 1) <= avl::c_join2()
                * emap_ht1()) by (nonlinear_arith)
                requires
                    avl::ht(l) <= map_ht(),
                    avl::ht(r) <= map_ht(),
                    emap_ht1() == map_ht() + 1,
            ;
            assert(max_entries() == 111) by (compute_only);
            assert(c_rm_root() == avl::c_join2() * emap_ht1() + 3 * (avl::c_pop() * emap_ht1())) by (nonlinear_arith)
                requires
                    c_rm_root() == (avl::c_join2() + 3 * avl::c_pop()) * emap_ht1(),
            ;
        }
        let t = self.t.take();
        let (t2, _k, v) = self.es.pop_root_b(t, Tracked(bud));
        self.t = t2;
        self.n = self.n - 1;
        proof {
            assert(v == old(self)@[old(self).root_rank()]);
            lemma_rm_held(old(self)@, old(self).root_rank(), old(self).held as int);
        }
        let rv = ent_res(&v);
        self.held = self.held - rv;
        // ruling POLLC-R1: each pending set drops a key, so it keeps within one per entry left.
        ix_drop1(&mut self.ix, &mut self.ctl, Tracked(bud));
        ix_drop1(&mut self.ix, &mut self.own, Tracked(bud));
        ix_drop1(&mut self.ix, &mut self.dat, Tracked(bud));
        proof {
            assert(s0 == avl::seq(l) + seq![(x, v)] + avl::seq(r));
            Self::lemma_remove_view(*old(self), *self, avl::seq(l), avl::seq(r), x, v);
        }
        v
    }
}

} // verus!

#[cfg(feature = "test-support")]
impl EntryMap {
    /// Test support: the entries in id order.
    pub(super) fn entries_vec(&self) -> Vec<&Entry> {
        let (mut v, mut c) = (Vec::new(), 0);
        while let Some(k) = self.es.ge_b(&self.t, c, Tracked::assume_new()) {
            v.push(self.es.get_le_b(&self.t, k, Tracked::assume_new()).unwrap().1);
            c = k + 1;
        }
        v
    }
}
