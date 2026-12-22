//! One transaction at a time over the volume: a write buffer and a page allocator, as the tree's `PageStore`. Page 0 holds the
//! head of the free list, the high-water mark and the root; a free page holds the number of the next one (0: none).
use crate::fmt::*;
use crate::redo::*;
use crate::refused::*;
#[allow(unused_imports)]
use crate::duo::Content;
#[cfg(verus_only)]
use crate::duo::{always, kind_found, kind_kept, lemma_found_kept, lemma_less_sure};
use crate::store::*;
use crate::table::*;
use crate::vol::*;
use db_disk::either::Flushes;
use db_disk::disk::*;
use db_disk::page::PAGE;
#[allow(unused_imports)]
use db_disk::part::*;
use dbspec::seams::*;
use dbtree::store::PageStore;
#[allow(unused_imports)]
use dbtree::tree::Pages;
#[cfg(verus_only)]
use dbtree::check::yes;
use std::sync::Arc;
use vstd::prelude::*;

verus! {

// --- formats ---

pub open spec fn link(next: u64) -> Seq<u8> {
    le64(next) + zeros((PAGE - 8) as nat)
}

/// What page 0 says.
#[derive(Clone, Copy)]
pub struct Meta {
    /// The first free page.
    pub head: u64,
    /// Pages from here on were never used.
    pub hwm: u64,
    pub root: u64,
}

pub open spec fn meta(m: Meta) -> Seq<u8> {
    le64(m.head) + le64(m.hwm) + le64(m.root) + zeros((PAGE - 24) as nat)
}

pub proof fn lemma_link(next: u64)
    ensures
        link(next).len() == PAGE,
        link(next).subrange(0, 8) == le64(next),
{
    assert(link(next).subrange(0, 8) =~= le64(next));
}

pub proof fn lemma_meta(m: Meta)
    ensures
        meta(m).len() == PAGE,
        meta(m).subrange(0, 8) == le64(m.head),
        meta(m).subrange(8, 16) == le64(m.hwm),
        meta(m).subrange(16, 24) == le64(m.root),
{
    assert(meta(m).subrange(0, 8) =~= le64(m.head));
    assert(meta(m).subrange(8, 16) =~= le64(m.hwm));
    assert(meta(m).subrange(16, 24) =~= le64(m.root));
}

pub proof fn lemma_meta_inj(m: Meta, n: Meta)
    requires
        meta(m) == meta(n),
    ensures
        m == n,
{
    lemma_meta(m);
    lemma_meta(n);
    lemma_le64_inj(m.head, n.head);
    lemma_le64_inj(m.hwm, n.hwm);
    lemma_le64_inj(m.root, n.root);
}

pub fn link_of(next: u64) -> (d: Vec<u8>)
    ensures
        d@ == link(next),
{
    let mut d: Vec<u8> = Vec::with_capacity(PAGE);
    push_le64(&mut d, next);
    assert(d@ =~= le64(next));
    fill(&mut d);
    d
}

pub fn meta_of(m: &Meta) -> (d: Vec<u8>)
    ensures
        d@ == meta(*m),
{
    let mut d: Vec<u8> = Vec::with_capacity(PAGE);
    push_le64(&mut d, m.head);
    push_le64(&mut d, m.hwm);
    push_le64(&mut d, m.root);
    assert(d@ =~= le64(m.head) + le64(m.hwm) + le64(m.root));
    fill(&mut d);
    d
}

// --- the allocator's state ---

/// `fl` is the free list, its head last.
pub open spec fn free_ok(w: Pgs, m: Meta, fl: Seq<u64>) -> bool {
    &&& 1 <= m.hwm <= w.len()
    &&& m.head == if fl.len() == 0 { 0 } else { fl.last() }
    &&& forall|i: int, j: int| #![trigger fl[i], fl[j]] 0 <= i < j < fl.len() ==> fl[i] != fl[j]
    &&& forall|i: int| 0 <= i < fl.len() ==> #[trigger] free_at(w, m, fl, i)
}

/// Entry `i` of the free list is a page that points to entry `i - 1`.
pub open spec fn free_at(w: Pgs, m: Meta, fl: Seq<u64>, i: int) -> bool {
    1 <= fl[i] < m.hwm && w[fl[i] as int] == Some(link(if i == 0 { 0 } else { fl[i - 1] }))
}

pub open spec fn used(m: Meta, fl: Seq<u64>, x: u64) -> bool {
    1 <= x < m.hwm && !fl.contains(x)
}

pub open spec fn used_ok(w: Pgs, m: Meta, fl: Seq<u64>) -> bool {
    forall|x: u64| #[trigger] used(m, fl, x) ==> (w[x as int] matches Some(d) && d.len() == PAGE)
}

pub open spec fn alloc_ok(w: Pgs, m: Meta, fl: Seq<u64>) -> bool {
    free_ok(w, m, fl) && used_ok(w, m, fl)
}

/// How many pages are in use.
pub open spec fn in_use(m: Meta, fl: Seq<u64>) -> int {
    m.hwm - 1 - fl.len()
}

/// They are as many as there are.
proof fn lemma_in_use(w: Pgs, m: Meta, fl: Seq<u64>, foot: Set<u64>)
    requires
        free_ok(w, m, fl),
        forall|x: u64| #[trigger] used(m, fl, x) <==> foot.contains(x),
    ensures
        in_use(m, fl) == foot.len(),
{
    let all = vstd::set_lib::set_int_range(1, m.hwm as int);
    vstd::set_lib::lemma_int_range(1, m.hwm as int);
    let ids = fl.map_values(|x: u64| x as int);
    assert(ids.no_duplicates());
    ids.unique_seq_to_set();
    let (f, g) = (ids.to_set(), foot.map(|x: u64| x as int));
    assert forall|x: int| #[trigger] f.contains(x) implies all.contains(x) by {
        let i = choose|i: int| 0 <= i < ids.len() && ids[i] == x;
        assert(free_at(w, m, fl, i));
    }
    vstd::set_lib::lemma_set_disjoint_lens(f, all.difference(f));
    assert(f + all.difference(f) =~= all);
    assert forall|x: int| #[trigger] g.contains(x) <==> all.difference(f).contains(x) by {
        if g.contains(x) {
            let y = choose|y: u64| foot.contains(y) && y as int == x;
            assert(used(m, fl, y));
            if f.contains(x) {
                let i = choose|i: int| 0 <= i < ids.len() && ids[i] == x;
                assert(fl.contains(y));
            }
        }
        if all.difference(f).contains(x) {
            let y = x as u64;
            if fl.contains(y) {
                let i = choose|i: int| 0 <= i < fl.len() && fl[i] == y;
                assert(ids[i] == x);
            }
            assert(used(m, fl, y));
        }
    }
    assert(g =~= all.difference(f));
    vstd::set_lib::lemma_map_size(foot, g, |x: u64| x as int);
}

/// A committed state: `alloc_ok`, with page 0 saying so.
pub open spec fn formed(s: Pgs, m: Meta, fl: Seq<u64>) -> bool {
    s.len() > 0 && s[0] == Some(meta(m)) && alloc_ok(s, m, fl)
}

/// The pages that count in a committed state are those below its high-water mark, and all are there.
pub proof fn lemma_formed_whole(s: Pgs, m: Meta, fl: Seq<u64>)
    requires
        formed(s, m, fl),
    ensures
        mark(s) == m.hwm,
        whole(s),
        some_to(s, m.hwm as int),
{
    lemma_meta(m);
    lemma_mark(s, meta(m), m.hwm);
    assert forall|b: int| 0 <= b < m.hwm implies #[trigger] s[b] is Some by {
        let x = b as u64;
        if b > 0 {
            if fl.contains(x) {
                let i = choose|i: int| 0 <= i < fl.len() && fl[i] == x;
                assert(free_at(s, m, fl, i));
            } else {
                assert(used(m, fl, x));
            }
        }
    }
}

/// Only the pages that count say whether a state is committed, and which.
pub proof fn lemma_formed_same(s: Pgs, t: Pgs, m: Meta, fl: Seq<u64>)
    requires
        formed(s, m, fl),
        s.len() <= t.len(),
        forall|b: int| 0 <= b < s.len() && b < mark(s) ==> #[trigger] t[b] == s[b],
    ensures
        formed(t, m, fl),
        used_map(t, m, fl) == used_map(s, m, fl),
{
    lemma_formed_whole(s, m, fl);
    assert forall|i: int| 0 <= i < fl.len() implies #[trigger] free_at(t, m, fl, i) by {
        assert(free_at(s, m, fl, i));
    }
    assert forall|x: u64| #[trigger] used(m, fl, x) implies (t[x as int] matches Some(d) && d.len() == PAGE) by {
        assert(s[x as int] is Some);
    }
    lemma_used_map(s, m, fl);
    lemma_used_map(t, m, fl);
    assert(used_map(s, m, fl) =~= used_map(t, m, fl));
}

pub proof fn lemma_formed_trim(s: Pgs, m: Meta, fl: Seq<u64>)
    ensures
        formed(trim(s), m, fl) <==> formed(s, m, fl),
        formed(s, m, fl) ==> used_map(trim(s), m, fl) == used_map(s, m, fl),
{
    lemma_trim(s);
    if formed(s, m, fl) {
        lemma_formed_same(s, trim(s), m, fl);
    }
    if formed(trim(s), m, fl) {
        lemma_formed_same(trim(s), s, m, fl);
    }
}

pub open spec fn below(n: nat) -> Set<u64> {
    Seq::new(n, |i: int| i as u64).to_set()
}

/// The pages in use and what they hold.
pub open spec fn used_map(w: Pgs, m: Meta, fl: Seq<u64>) -> Pages {
    Map::new(below(m.hwm as nat).filter(|x: u64| used(m, fl, x)), |x: u64| w[x as int]->0)
}

/// The free list is a function of the pages and its head.
pub proof fn lemma_free_unique(w: Pgs, m: Meta, f: Seq<u64>, g: Seq<u64>)
    requires
        forall|i: int| 0 <= i < f.len() ==> #[trigger] free_at(w, m, f, i),
        forall|i: int| 0 <= i < g.len() ==> #[trigger] free_at(w, m, g, i),
        (if f.len() == 0 { 0 } else { f.last() }) == (if g.len() == 0 { 0 } else { g.last() }),
    ensures
        f == g,
    decreases f.len(),
{
    let (a, b) = (f.len() - 1, g.len() - 1);
    if f.len() > 0 {
        assert(free_at(w, m, f, a));
    }
    if g.len() > 0 {
        assert(free_at(w, m, g, b));
    }
    if f.len() > 0 && g.len() > 0 {
        let x: u64 = if a == 0 { 0 } else { f[a - 1] };
        let y: u64 = if b == 0 { 0 } else { g[b - 1] };
        lemma_link(x);
        lemma_link(y);
        lemma_le64_inj(x, y);
        let (f1, g1) = (f.drop_last(), g.drop_last());
        assert forall|i: int| 0 <= i < f1.len() implies #[trigger] free_at(w, m, f1, i) by {
            assert(free_at(w, m, f, i));
        }
        assert forall|i: int| 0 <= i < g1.len() implies #[trigger] free_at(w, m, g1, i) by {
            assert(free_at(w, m, g, i));
        }
        lemma_free_unique(w, m, f1, g1);
        assert(f =~= f1.push(f.last()));
        assert(g =~= g1.push(g.last()));
    } else {
        assert(f =~= g);
    }
}

pub proof fn lemma_below(n: nat, x: u64)
    requires
        n <= u64::MAX,
    ensures
        below(n).contains(x) <==> x < n,
{
    let s = Seq::new(n, |i: int| i as u64);
    if x < n {
        assert(s[x as int] == x);
    }
}

pub proof fn lemma_used_map(w: Pgs, m: Meta, fl: Seq<u64>)
    ensures
        forall|x: u64| #[trigger] used_map(w, m, fl).contains_key(x) <==> used(m, fl, x),
        forall|x: u64| #[trigger] used(m, fl, x) ==> used_map(w, m, fl)[x] == w[x as int]->0,
{
    assert forall|x: u64| #[trigger] used_map(w, m, fl).contains_key(x) <==> used(m, fl, x) by {
        lemma_below(m.hwm as nat, x);
    }
    assert forall|x: u64| #[trigger] used(m, fl, x) implies used_map(w, m, fl)[x] == w[x as int]->0 by {
        assert(used_map(w, m, fl).contains_key(x));
    }
}

// --- the pager ---

/// No database with a log of `log` blocks fits on `blocks` blocks: there is no room for the log or for four pages (`pages_with`).
pub open spec fn too_small(blocks: nat, log: u64) -> bool {
    no_room(blocks, log as nat) || pages_with(blocks, log as nat) < 4 || blocks > usize::MAX
}

pub struct Pager<D: Disk> {
    vol: Vol<D>,
    /// This transaction's pages.
    dirty: Table<Arc<Vec<u8>>>,
    /// The allocator now, and as committed.
    m: Meta,
    m0: Meta,
    fl: Ghost<Seq<u64>>,
    fl0: Ghost<Seq<u64>>,
    /// Calls of `read`; calls of `write`, `alloc` and `free`; those of the latter made before this transaction.
    r: Ghost<nat>,
    w: Ghost<nat>,
    w0: Ghost<nat>,
}

/// What a transaction has to go with, the same all through it: the pages no one used when it began, what `ghost_writes` was
/// then, and the blocks of the log and how often it flushes, and since when block 0 says that.
pub ghost struct Room {
    pub spare: int,
    pub writes: nat,
    pub flushes: Flushes,
    /// `dbpager::duo::Duo::since`.
    pub since: nat,
    pub log: nat,
    /// Of these, those not in use, and the bytes for them that wait for a `sync`.
    pub free: int,
    pub queue: nat,
}

impl Room {
    /// The most writes and flushes a commit that changes `n` pages makes: those of the pages and the page that names the root.
    pub open spec fn append_calls(self, n: nat) -> nat {
        append_calls(self.flushes, n + 1, self.queue, self.free, self.log)
    }

    /// And the `sync` after it.
    pub open spec fn sync_calls(self) -> nat {
        sync_calls(self.flushes, self.queue)
    }

    /// `r` after a commit that changed at most `n` pages, which made the ones before it durable if `flushed`.
    pub open spec fn appended(self, r: Room, n: nat, flushed: bool) -> bool {
        &&& r.log == self.log
        &&& r.flushes == self.flushes
        &&& r.since == self.since
        &&& r.queue <= queued(n + 1, if flushed { 0 } else { self.queue })
        &&& r.free == if flushed { self.log as int } else { self.free }
    }

    /// `r` after a `sync`.
    pub open spec fn synced(self, r: Room) -> bool {
        &&& r.log == self.log
        &&& r.flushes == self.flushes
        &&& r.since == self.since
        &&& r.queue == 0
        &&& r.free == self.free - sync_blocks(self.flushes, self.queue)
    }

    /// The most writes and flushes a flush away from here makes, one that empties the log if it `tidies`.
    pub open spec fn flush_calls(self, tidies: bool) -> nat {
        flush_calls(self.flushes, self.queue, self.log, tidies)
    }

    /// `r` after that.
    pub open spec fn landed(self, r: Room, tidies: bool) -> bool {
        ||| self.synced(r)
        ||| tidies && r.log == self.log && r.flushes == self.flushes && r.since == self.since && r.queue == 0 && r.free == self.log
    }

    /// Enough for `n` page changes, the last of which finds a page still: neither the pages nor the log can run out.
    pub open spec fn takes(self, n: nat) -> bool {
        n < self.spare && takes(self.flushes, self.log, n + 1)
    }
}

/// `s` under the pages `dirty`.
pub open spec fn working(s: Pgs, dirty: Map<u64, Seq<u8>>) -> Pgs {
    Seq::new(s.len(), |b: int| or(at(dirty, b), s[b]))
}

proof fn lemma_whole_formed(s: Pgs)
    requires
        is_formed(trim(s)),
    ensures
        is_formed(s),
{
    let (a, gl) = choose|m: Meta, fl: Seq<u64>| #[trigger] formed(trim(s), m, fl);
    lemma_formed_trim(s, a, gl);
}

impl<D: Disk> Pager<D> {
    pub closed spec fn inv(&self) -> bool {
        &&& self.vol.inv()
        &&& self.vol.pgs().len() < usize::MAX
        &&& self.dirty.inv()
        &&& paged(self.dirty@, self.vol.pgs().len())
        &&& self.dirty@.len() + self.w0@ <= self.w@
        &&& in_use(self.m, self.fl@) + self.w0@ <= in_use(self.m0, self.fl0@) + self.w@
        &&& !self.dead() ==> {
            &&& alloc_ok(self.now(), self.m, self.fl@)
            &&& formed(self.vol.pgs(), self.m0, self.fl0@)
            &&& whole(self.vol.safe())
        }
    }

    pub closed spec fn dead(&self) -> bool {
        self.vol.dead()
    }

    /// The device, while it is lent (`Vol::lent`).
    pub closed spec fn lent(&self) -> Option<Loan<D>> {
        self.vol.lent()
    }

    /// Keeps about `pages` pages of 4 KiB in memory from now on, instead of the 8 MiB there are at the start. It changes no answer, only the time they take.
    pub fn keep(&self, pages: usize) {
        self.vol.keep(pages)
    }

    /// `s` is a step of a scrub that began at `from`: each committed page from there to where the next step begins, or to the last one in
    /// use, is in the list or was found as it was committed: on the device, or in memory if the log has it (`Scrub::logged`).
    pub open spec fn scrubbed(&self, from: u64, s: Scrub) -> bool {
        &&& s.next matches Some(k) ==> from < k < self.used_to()
        &&& checked(self.pgs(), from as int, if s.next is Some { s.next->0 as int } else { self.used_to() }, s.bad@, s.got@)
    }

    /// The committed pages in use, those on the free list too, are below this.
    pub closed spec fn used_to(&self) -> int {
        self.m0.hwm as int
    }

    /// Looks at `n` pages from `from` on, one at least (`Vol::check`).
    pub fn check(&self, from: u64, n: u64) -> (r: Scrub)
        requires
            self.inv(),
            !self.dead(),
            self.lent() is None,
        ensures
            self.scrubbed(from, r),
            r.bad@.len() > 0 ==> self.faulty(),
    {
        let end = self.m0.hwm;
        if from >= end {
            return Scrub { next: None, bad: Vec::new(), logged: 0, got: Ghost(Map::empty()) };
        }
        let hi = if n < end - from {
            from + if n == 0 { 1 } else { n }
        } else {
            end
        };
        proof {
            lemma_formed_whole(self.vol.pgs(), self.m0, self.fl0@);
        }
        let (bad, logged, got) = self.vol.check(from, hi);
        Scrub { next: if hi < end { Some(hi) } else { None }, bad, logged, got }
    }

    pub fn is_lent(&self) -> (r: bool)
        ensures
            r == (self.lent() is Some),
    {
        self.vol.is_lent()
    }

    /// All that is said of a store but whether its device is lent.
    pub open spec fn like(&self, o: &Self) -> bool {
        &&& self.pgs() == o.pgs()
        &&& self.safe() == o.safe()
        &&& self.hist() == o.hist()
        &&& self.dev() == o.dev()
        &&& self.dead() == o.dead()
        &&& self.faulty() == o.faulty()
        &&& self.meta() == o.meta()
        &&& self.free_list() == o.free_list()
        &&& self.now() == o.now()
        &&& self.clean() == o.clean()
        &&& self.room() == o.room()
        &&& self.pending() == o.pending()
        &&& self.held() == o.held()
        &&& self.log_blocks() == o.log_blocks()
    }

    /// Lets go of the device for a flush, if any commit waits for one (`Vol::lend`).
    pub fn lend(&mut self) -> (r: Option<Loan<D>>)
        requires
            old(self).inv(),
            !old(self).dead(),
            old(self).lent() is None,
        ensures
            final(self).inv(),
            final(self).like(old(self)),
            r is None ==> *final(self) == *old(self) && final(self).safe() == trim(final(self).pgs()),
            r matches Some(l) ==> l.inv() && final(self).lent() == Some(l) && l.dev() == final(self).dev(),
    {
        let r = self.vol.lend(true);
        proof {
            self.vol.lemma_idle();
        }
        r
    }

    pub proof fn lemma_lent(&self)
        requires
            self.inv(),
            self.lent() is Some,
        ensures
            !self.dead(),
    {
        self.vol.lemma_lent();
    }

    /// The device may fail. The same over a store's whole life.
    pub closed spec fn faulty(&self) -> bool {
        self.vol.faulty()
    }

    pub closed spec fn now(&self) -> Pgs {
        working(self.vol.pgs(), self.dirty@)
    }

    /// The committed pages.
    pub closed spec fn pgs(&self) -> Pgs {
        self.vol.pgs()
    }

    /// The pages that count that a crash returns to: the committed ones when the last `sync` returned.
    pub closed spec fn safe(&self) -> Pgs {
        trim(self.vol.safe())
    }

    pub closed spec fn hist(&self) -> History<Pgs> {
        self.vol.hist()
    }

    /// No transaction is under way: everything is as committed.
    pub closed spec fn clean(&self) -> bool {
        self.dirty@.len() == 0 && self.m == self.m0 && self.fl@ == self.fl0@ && self.w0@ == self.w@
    }

    pub closed spec fn meta(&self) -> Meta {
        self.m
    }

    pub closed spec fn free_list(&self) -> Seq<u64> {
        self.fl@
    }

    pub closed spec fn ghost_reads(&self) -> nat {
        self.r@
    }

    pub closed spec fn ghost_writes(&self) -> nat {
        self.w@
    }

    pub closed spec fn room(&self) -> Room {
        Room { spare: self.vol.pgs().len() - 1 - in_use(self.m0, self.fl0@), writes: self.w0@, flushes: self.vol.flushes(), since: self.vol.since(), log: self.vol.cap(), free: self.vol.free(), queue: self.vol.queue() }
    }

    /// Pages this transaction has changed.
    pub closed spec fn pending(&self) -> nat {
        self.dirty@.len()
    }

    /// Each call changes at most one page.
    pub proof fn lemma_pending(&self)
        requires
            self.inv(),
        ensures
            self.room().writes + self.pending() <= self.ghost_writes(),
            self.clean() ==> self.pending() == 0 && self.room().writes == self.ghost_writes(),
            self.full() ==> self.room().writes + self.room().spare <= self.ghost_writes(),
    {
    }

    /// Pages in memory besides the cache's `SETS * WAYS`: those the log holds, and those this transaction has changed.
    pub closed spec fn held(&self) -> nat {
        self.vol.held() + self.pending()
    }

    /// Memory does not grow with the file: it is what the log has blocks and the transaction has pages.
    pub proof fn lemma_held(&self)
        requires
            self.inv(),
            !self.dead(),
        ensures
            self.held() <= self.log_blocks() + self.pending(),
    {
        self.vol.lemma_held();
    }

    /// Blocks the empty log has room for. The same over a store's whole life.
    pub closed spec fn log_blocks(&self) -> nat {
        self.vol.cap()
    }

    /// The device. Its `trace` is the past: every state it was in.
    pub closed spec fn dev(&self) -> DiskState {
        self.vol.dev()
    }

    /// A crash now, or in any call since the file was made or opened, leaves a file with the same kind of log.
    pub proof fn lemma_kind(&self)
        requires
            self.inv(),
        ensures
            self.room().since < self.dev().trace.len(),
            always(self.dev().trace, self.room().since as int, self.room().flushes),
    {
        self.vol.lemma_kind();
    }

    /// How often a commit flushes.
    pub fn flushes_exec(&self) -> (k: Flushes)
        ensures
            k == self.room().flushes,
    {
        self.vol.flushes_exec()
    }

    pub proof fn lemma_dev(&self)
        requires
            self.inv(),
        ensures
            self.dead() == self.dev().dead,
            self.dev().trace.len() > 0,
            self.dev().trace.last() == self.dev().media,
    {
        self.vol.lemma_dev();
    }

    pub proof fn lemma_past(&self)
        ensures
            self.hist() == hist_of(self.dev().trace),
    {
    }

    /// What a commit would leave is a well-formed state with the same pages in use.
    pub proof fn lemma_target(&self)
        requires
            self.inv(),
            !self.dead(),
        ensures
            formed(self.target(), self.meta(), self.free_list()),
            used_map(self.target(), self.meta(), self.free_list()) == self.live(),
            self.target().len() <= u64::MAX,
    {
        lemma_formed(self.now(), self.m, self.fl@);
    }

    pub open spec fn live(&self) -> Pages {
        used_map(self.now(), self.meta(), self.free_list())
    }

    pub proof fn lemma_durable(&self)
        requires
            self.inv(),
            !self.dead(),
        ensures
            durable(self.hist(), self.safe()),
    {
        self.vol.lemma_durable();
    }

    pub proof fn lemma_log(&self)
        ensures
            self.room().log == self.log_blocks(),
    {
    }

    /// Pages the file has, but for page 0.
    pub closed spec fn total(&self) -> int {
        self.vol.pgs().len() - 1
    }

    /// When nothing is under way, the pages that are not spare are those in use.
    pub proof fn lemma_total(&self, foot: Set<u64>)
        requires
            self.inv(),
            !self.dead(),
            self.clean(),
            forall|x: u64| #[trigger] used(self.meta(), self.free_list(), x) <==> foot.contains(x),
        ensures
            self.total() == self.room().spare + foot.len(),
            sized(self.dev(), self.log_blocks() as int, self.total() + 1),
    {
        self.vol.lemma_count();
        assert forall|x: u64| #[trigger] used(self.m, self.fl@, x) <==> foot.contains(x) by {
            assert(used(self.meta(), self.free_list(), x) <==> foot.contains(x));
        }
        lemma_in_use(self.pgs(), self.m0, self.fl0@, foot);
    }

    /// When nothing is under way, the committed pages are the ones in use now.
    pub proof fn lemma_clean(&self)
        requires
            self.inv(),
            !self.dead(),
            self.clean(),
        ensures
            formed(self.pgs(), self.meta(), self.free_list()),
            self.now() == self.pgs(),
            self.pgs().len() <= u64::MAX,
    {
        lemma_no_dirty(self.dirty@);
    }

    /// The device, given back.
    pub fn into_dev(self) -> (r: D)
        requires
            self.lent() is None,
        ensures
            r@ == self.dev(),
    {
        self.vol.into_dev()
    }

    pub fn root(&self) -> (r: u64)
        ensures
            r == self.meta().root,
    {
        self.m.root
    }

    pub fn set_root(&mut self, root: u64)
        requires
            old(self).inv(),
            !old(self).dead(),
        ensures
            final(self).lent() == old(self).lent(),
            final(self).inv(),
            !final(self).dead(),
            final(self).pgs() == old(self).pgs(),
            final(self).safe() == old(self).safe(),
            final(self).hist() == old(self).hist(),
            final(self).live() == old(self).live(),
            final(self).faulty() == old(self).faulty(),
            final(self).room() == old(self).room(),
            final(self).ghost_writes() == old(self).ghost_writes(),
            final(self).pending() == old(self).pending(),
            final(self).dev() == old(self).dev(),
            final(self).meta().root == root,
    {
        self.m.root = root;
        proof {
            assert forall|i: int| 0 <= i < self.fl@.len() implies #[trigger] free_at(self.now(), self.m, self.fl@, i) by {
                assert(free_at(old(self).now(), old(self).m, self.fl@, i));
            }
            assert forall|x: u64| #[trigger] used(self.m, self.fl@, x) implies (self.now()[x as int] matches Some(d) && d.len() == PAGE) by {
                assert(used(old(self).m, self.fl@, x));
            }
            assert(forall|x: u64| used(self.m, self.fl@, x) <==> used(old(self).m, self.fl@, x));
            lemma_used_map(self.now(), self.m, self.fl@);
            lemma_used_map(old(self).now(), old(self).m, self.fl@);
            assert(self.live() =~= old(self).live());
        }
    }

    /// Page `id` of the transaction.
    fn get(&self, id: u64) -> (r: Result<Arc<Vec<u8>>, DbError>)
        requires
            self.inv(),
            !self.dead(),
            id < self.pgs().len(),
        ensures
            r matches Ok(d) ==> d@.len() == PAGE && (self.now()[id as int] matches Some(x) ==> d@ == x),
            r matches Err(e) ==> e is Read || e is Corrupt || e is Busy,
            r matches Err(e) ==> e is Busy ==> self.lent() is Some,
            self.now()[id as int] is Some && r is Err ==> self.faulty() || self.lent() is Some,
    {
        assert(self.now()[id as int] == or(at(self.dirty@, id as int), self.pgs()[id as int]));
        if let Some(d) = self.dirty.get(id) {
            return Ok(d.clone());
        }
        self.vol.read(id)
    }

    fn put(&mut self, id: u64, d: Vec<u8>)
        requires
            old(self).dirty.inv(),
            paged(old(self).dirty@, old(self).vol.pgs().len()),
            old(self).vol.pgs().len() < usize::MAX,
            id < old(self).vol.pgs().len(),
            d@.len() == PAGE,
        ensures
            final(self).dirty.inv(),
            paged(final(self).dirty@, old(self).vol.pgs().len()),
            final(self).now() == old(self).now().update(id as int, Some(d@)),
            final(self).dirty@.len() <= old(self).dirty@.len() + 1,
            *final(self) == (Pager { dirty: final(self).dirty, ..*old(self) }),
    {
        proof {
            lemma_fewer(self.dirty@, self.vol.pgs().len());
        }
        self.dirty.set(id, Arc::new(d));
        assert(self.now() =~= old(self).now().update(id as int, Some(d@)));
    }

    /// Whether no page is left.
    pub fn is_full(&self) -> (r: bool)
        requires
            self.inv(),
            !self.dead(),
        ensures
            r == self.full(),
    {
        proof {
            if self.fl@.len() > 0 {
                assert(free_at(self.now(), self.m, self.fl@, self.fl@.len() - 1));
            }
        }
        self.m.head == 0 && self.m.hwm >= self.vol.len() as u64
    }

    /// Drops the transaction: everything is as committed again.
    pub fn rollback(&mut self)
        requires
            old(self).inv(),
            !old(self).dead(),
        ensures
            final(self).lent() == old(self).lent(),
            final(self).inv(),
            !final(self).dead(),
            final(self).clean(),
            final(self).pgs() == old(self).pgs(),
            final(self).safe() == old(self).safe(),
            final(self).hist() == old(self).hist(),
            final(self).ghost_writes() == old(self).ghost_writes(),
            final(self).faulty() == old(self).faulty(),
            final(self).dev() == old(self).dev(),
            final(self).room() == (Room { writes: final(self).room().writes, ..old(self).room() }),
    {
        self.dirty = Table::new();
        self.m = self.m0;
        self.fl = Ghost(self.fl0@);
        self.w0 = Ghost(self.w@);
        proof {
            lemma_no_dirty(self.dirty@);
        }
    }

    /// What a commit makes of the pages.
    pub open spec fn target(&self) -> Pgs {
        self.now().update(0, Some(meta(self.meta())))
    }

    /// The pages that a commit writes, page 0 with the head of the store among them. The transaction is empty then, but for what it did to that.
    fn batch(&mut self) -> (ws: Vec<(u64, Arc<Vec<u8>>)>)
        requires
            old(self).inv(),
            !old(self).dead(),
        ensures
            *final(self) == (Pager { dirty: final(self).dirty, w0: old(self).w, ..*old(self) }),
            final(self).dirty.inv(),
            final(self).dirty@.len() == 0,
            once(ws@),
            forall|j: int| 0 <= j < ws@.len() ==> (#[trigger] ws@[j]).0 < old(self).vol.pgs().len() && ws@[j].1@.len() == PAGE,
            ws@.len() <= old(self).pending() + 1,
            put_all(old(self).pgs(), ws@) == old(self).target(),
            alloc_ok(old(self).target(), old(self).m, old(self).fl@),
            formed(old(self).target(), old(self).m, old(self).fl@),
            whole(old(self).target()),
            whole(old(self).pgs()),
    {
        let ghost o = *self;
        let ghost t = o.target();
        self.put(0, meta_of(&self.m));
        proof {
            lemma_meta(o.m);
            lemma_formed(o.now(), o.m, o.fl@);
        }
        let ghost d1 = self.dirty@;
        let ws = self.dirty.drain();
        proof {
            lemma_formed_whole(t, o.m, o.fl@);
            lemma_formed_whole(o.pgs(), o.m0, o.fl0@);
            assert(working(o.pgs(), d1) == t);
            assert forall|b: int| 0 <= b < t.len() implies or(#[trigger] last_write(ws@, b), o.pgs()[b]) == t[b] by {
                lemma_drained(ws@, d1, b);
                assert(working(o.pgs(), d1)[b] == or(at(d1, b), o.pgs()[b]));
            }
            assert(put_all(o.pgs(), ws@) =~= t);
        }
        self.w0 = Ghost(self.w@);
        proof {
            lemma_no_dirty(self.dirty@);
        }
        ws
    }

    /// Commits the transaction: all of it or none. A crash still returns to `safe` until the next `sync`; if the log has no room,
    /// what was committed before is made durable first, and `Ok` says so. An `Err` but `Io` drops the transaction.
    pub fn commit(&mut self) -> (r: Result<bool, DbError>)
        requires
            old(self).inv(),
            !old(self).dead(),
            old(self).lent() is None,
        ensures
            final(self).lent() is None,
            final(self).inv(),
            final(self).faulty() == old(self).faulty(),
            atomic(old(self).hist(), final(self).hist(), old(self).safe(), trim(old(self).pgs())),
            steps(old(self).dev(), final(self).dev(), any()),
            calls(old(self).dev(), final(self).dev()) <= old(self).room().append_calls(old(self).pending()),
            final(self).room().flushes == old(self).room().flushes,
            final(self).room().since == old(self).room().since,
            r matches Ok(flushed) ==> {
                &&& !final(self).dead()
                &&& old(self).room().appended(final(self).room(), old(self).pending(), flushed)
                &&& flushed ==> final(self).safe() == trim(old(self).pgs())
                &&& !flushed ==> final(self).safe() == old(self).safe() && final(self).hist() == old(self).hist()
                &&& final(self).clean()
                &&& final(self).pgs() == old(self).target()
                &&& final(self).meta() == old(self).meta()
                &&& final(self).live() == old(self).live()
            },
            r matches Err(e) ==> {
                ||| e is Io && final(self).dead() && old(self).faulty()
                ||| {
                    &&& !(e is Io) && !final(self).dead()
                    &&& final(self).clean()
                    &&& final(self).pgs() == old(self).pgs()
                    &&& final(self).safe() == old(self).safe()
                    &&& final(self).hist() == old(self).hist()
                    &&& final(self).room() == (Room { writes: final(self).room().writes, ..old(self).room() })
                    // no room in the log, or a checkpoint could not read a table
                    &&& if e is TooBig {
                        !takes(old(self).room().flushes, old(self).room().log, old(self).pending() + 1)
                    } else {
                        (e is Read || e is Corrupt) && old(self).faulty()
                    }
                }
            },
    {
        let ghost o = *self;
        let ws = self.batch();
        proof {
            lemma_no_dirty(self.dirty@);
            lemma_takes(o.vol.flushes(), ws@.len(), o.pending() + 1);
            lemma_append_calls(o.vol.flushes(), ws@.len(), o.pending() + 1, o.vol.queue(), o.vol.free(), o.vol.cap());
            lemma_append_calls(o.vol.flushes(), ws@.len(), o.pending() + 1, 0, o.vol.free(), o.vol.cap());
        }
        match self.vol.append(ws) {
            Ok(flushed) => {
                self.m0 = self.m;
                self.fl0 = Ghost(self.fl@);
                Ok(flushed)
            },
            Err(e) => {
                self.m = self.m0;
                self.fl = Ghost(self.fl0@);
                Err(e)
            },
        }
    }

    /// Makes every commit durable, all at once.
    pub fn sync(&mut self) -> (r: Result<(), DbError>)
        requires
            old(self).inv(),
            !old(self).dead(),
            old(self).lent() is None,
        ensures
            final(self).lent() is None,
            final(self).inv(),
            final(self).faulty() == old(self).faulty(),
            atomic(old(self).hist(), final(self).hist(), old(self).safe(), trim(old(self).pgs())),
            steps(old(self).dev(), final(self).dev(), any()),
            calls(old(self).dev(), final(self).dev()) <= old(self).room().sync_calls(),
            r is Ok ==> old(self).room().synced(final(self).room()),
            final(self).room().spare == old(self).room().spare,
            final(self).room().log == old(self).room().log,
            final(self).room().flushes == old(self).room().flushes,
            final(self).room().since == old(self).room().since,
            r is Ok ==> {
                &&& !final(self).dead()
                &&& final(self).clean() == old(self).clean()
                &&& final(self).pgs() == old(self).pgs()
                &&& final(self).safe() == trim(old(self).pgs())
                &&& final(self).meta() == old(self).meta()
                &&& final(self).free_list() == old(self).free_list()
                &&& final(self).live() == old(self).live()
            },
            r matches Err(e) ==> e is Io && final(self).dead() && old(self).faulty(),
    {
        proof {
            if !self.dead() {
                lemma_formed_whole(self.vol.pgs(), self.m0, self.fl0@);
            }
        }
        let r = self.vol.sync();
        proof {
            self.vol.lemma_idle();
        }
        r
    }

    /// The device is back, and every commit durable if the flush worked.
    pub fn land(&mut self, l: Loan<D>, r: Result<(), DbError>, Ghost(from): Ghost<Loan<D>>)
        requires
            old(self).inv(),
            old(self).lent() == Some(from),
            from.flushed(&l, r is Ok),
            r matches Err(e) ==> e is Io,
        ensures
            final(self).lent() is None,
            final(self).inv(),
            final(self).faulty() == old(self).faulty(),
            atomic(old(self).hist(), final(self).hist(), old(self).safe(), trim(old(self).pgs())),
            steps(old(self).dev(), final(self).dev(), any()),
            calls(old(self).dev(), final(self).dev()) <= old(self).room().flush_calls(from.tidies()),
            r is Ok ==> old(self).room().landed(final(self).room(), from.tidies()),
            final(self).room().spare == old(self).room().spare,
            final(self).room().log == old(self).room().log,
            final(self).room().flushes == old(self).room().flushes,
            final(self).room().since == old(self).room().since,
            r is Ok ==> {
                &&& !final(self).dead()
                &&& final(self).clean() == old(self).clean()
                &&& final(self).pgs() == old(self).pgs()
                &&& final(self).safe() == trim(old(self).pgs())
                &&& final(self).meta() == old(self).meta()
                &&& final(self).free_list() == old(self).free_list()
                &&& final(self).live() == old(self).live()
            },
            r matches Err(e) ==> e is Io && final(self).dead() && old(self).faulty(),
    {
        proof {
            self.vol.lemma_lent();
            lemma_formed_whole(self.vol.pgs(), self.m0, self.fl0@);
        }
        self.vol.land(l, r, Ghost(from));
        proof {
            self.vol.lemma_idle();
        }
    }

    /// With no transaction under way on a volume in the committed state `m`, `fl`.
    fn fresh(vol: Vol<D>, m: Meta, Ghost(fl): Ghost<Seq<u64>>) -> (p: Self)
        requires
            vol.inv(),
            !vol.dead(),
            vol.idle(),
            formed(vol.pgs(), m, fl),
            vol.lent() is None,
        ensures
            p.lent() is None,
            p.inv(),
            !p.dead(),
            p.clean(),
            p.meta() == m,
            p.free_list() == fl,
            p.now() == vol.pgs(),
            p.pgs() == vol.pgs(),
            p.safe() == trim(vol.pgs()),
            p.dev() == vol.dev(),
            p.faulty() == vol.faulty(),
            p.room() == (Room { spare: vol.pgs().len() - 1 - in_use(m, fl), writes: 0, flushes: vol.flushes(), since: vol.since(), log: vol.cap(), free: vol.free(), queue: vol.queue() }),
    {
        let n = vol.len();
        let p = Pager {
            vol,
            dirty: Table::new(),
            m,
            m0: m,
            fl: Ghost(fl),
            fl0: Ghost(fl),
            r: Ghost(0),
            w: Ghost(0),
            w0: Ghost(0),
        };
        proof {
            lemma_no_dirty(p.dirty@);
            vol.lemma_idle();
            lemma_formed_whole(vol.pgs(), m, fl);
        }
        p
    }

    /// A new store with no page in use and a log of `log` blocks that flushes as `k` says. Nothing is promised about a crash before it returns.
    pub fn create(dev: D, log: u64, what: Content, k: Flushes) -> (r: Result<Self, DbError>)
        requires
            dev@.ready(),
        ensures
            r matches Ok(p) ==> {
                &&& p.inv()
                &&& !p.dead()
                &&& p.lent() is None
                &&& p.live() == Map::<u64, Seq<u8>>::empty()
                &&& steps(dev@, p.dev(), any())
                &&& p.clean()
                &&& p.faulty() == dev@.faulty
                &&& p.room().spare == pages_with(dev@.blocks(), log as nat) - 1
                &&& p.room().log == log - 1
                &&& p.room().flushes == k
                &&& log >= 5
            },
            r is Err ==> dev@.faulty || too_small(dev@.blocks(), log),
    {
        let ghost d0 = dev@;
        let mut vol = Vol::create(dev, log, what, k)?;
        let n = vol.len();
        if n == 0 {
            return Err(DbError::Full);
        }
        let m = Meta { head: 0, hwm: 1, root: 0 };
        let mut ws: Vec<(u64, Arc<Vec<u8>>)> = Vec::with_capacity(1);
        ws.push((0, Arc::new(meta_of(&m))));
        proof {
            lemma_meta(m);
        }
        let ghost w = ws@;
        let ghost d1 = vol.dev();
        proof {
            lemma_takes_few(vol.flushes(), vol.cap(), 1);
        }
        vol.commit(ws)?;
        let p = Self::fresh(vol, m, Ghost(Seq::empty()));
        proof {
            lemma_steps_trans(d0, d1, p.dev(), any());
            assert(w.last().0 == 0);
            lemma_used_map(p.now(), m, Seq::empty());
            assert(p.live() =~= Map::<u64, Seq<u8>>::empty());
        }
        Ok(p)
    }

    /// Opens a store as a crash left it, provided every outcome of that crash is a committed state.
    pub fn open(dev: D) -> (r: Result<Self, NotOpened<D>>)
        requires
            dev@.ready(),
            all_formed(dev@.media),
        ensures
            r matches Ok(p) ==> {
                &&& p.inv()
                &&& !p.dead()
                &&& p.lent() is None
                &&& p.clean()
                &&& p.safe() == trim(p.pgs())
                &&& after_crash(dev@.media, Some(trim(p.pgs())))
                &&& p.faulty() == dev@.faulty
                &&& steps(dev@, p.dev(), any())
                &&& calls(dev@, p.dev()) <= open_calls(p.room().flushes, p.room().log as int, dev@.blocks() as int)
                &&& unhurt(dev@, p.dev())
                &&& kind_found(dev@, true, p.room().flushes, p.room().since)
            },
            r matches Err(e) ==> {
                &&& steps(dev@, e.dev@, any())
                &&& gave_up(dev@, e.dev@)
                &&& fair(e.why, dev@)
                &&& unhurt(dev@, e.dev@)
                &&& kind_kept(dev@, e.dev@)
                &&& dev@.faulty || dev@.blocks() > usize::MAX
            },
    {
        hide(steps);
        hide(unhurt);
        hide(atomic);
        hide(after_crash);
        hide(kind_found);
        hide(kind_kept);
        hide(file_sure);
        let ghost m0 = dev@.media;
        proof {
            lemma_readable(m0);
        }
        let vol = Vol::open(dev, true)?;
        let n = vol.len();
        let ghost s = vol.pgs();
        let ghost (m, fl) = choose|m: Meta, fl: Seq<u64>| #[trigger] formed(s, m, fl);
        proof {
            vol.lemma_came_from(m0);
            assert(is_formed(trim(s)));
            lemma_whole_formed(s);
            lemma_meta(m);
        }
        let d = match vol.read(0) {
            Ok(d) => d,
            Err(e) => {
                proof {
                    let cap = vol.cap() as int;
                    assert(calls(dev@, vol.dev()) <= open_calls(vol.flushes(), cap, dev@.blocks() as int));
                    vol.lemma_kind();
                    lemma_found_kept(dev@, vol.dev(), vol.flushes(), vol.since());
                }
                return Err(NotOpened { why: unread(e), dev: vol.into_dev() });
            },
        };
        let m1 = Meta {
            head: read_le64(&d, 0, Ghost(m.head)),
            hwm: read_le64(&d, 8, Ghost(m.hwm)),
            root: read_le64(&d, 16, Ghost(m.root)),
        };
        let p = Self::fresh(vol, m1, Ghost(fl));
        Ok(p)
    }

    /// Opens a store of any bytes, and says which pages are in use. What it takes for the committed state it has written
    /// itself, all of it, so later reads cannot find another. What the pages in use hold is for the caller to check.
    pub fn open_checked(dev: D) -> (r: Result<(Self, Vec<bool>), NotOpened<D>>)
        requires
            dev@.ready(),
        ensures
            r matches Ok((p, av)) ==> {
                &&& p.inv()
                &&& !p.dead()
                &&& p.lent() is None
                &&& p.clean()
                &&& p.safe() == trim(p.pgs())
                &&& p.faulty() == dev@.faulty
                &&& av@.len() <= p.pgs().len()
                &&& forall|x: u64| #[trigger] yes(av@, x) <==> used(p.meta(), p.free_list(), x)
                &&& !p.faulty() ==> after_crash(dev@.media, Some(trim(p.pgs())))
                &&& all_formed(dev@.media) ==> after_crash(dev@.media, Some(trim(p.pgs()))) && unhurt(dev@, p.dev())
                &&& steps(dev@, p.dev(), any())
                &&& calls(dev@, p.dev()) <= checked_calls(p.room().flushes, p.room().log as int, dev@.blocks() as int)
                &&& gave_up_checked(dev@, p.dev())
                &&& kind_found(dev@, all_formed(dev@.media), p.room().flushes, p.room().since)
            },
            r matches Err(e) ==> {
                &&& steps(dev@, e.dev@, any())
                &&& fair(e.why, dev@)
                &&& gave_up_checked(dev@, e.dev@)
                &&& all_formed(dev@.media) ==> unhurt(dev@, e.dev@) && kind_kept(dev@, e.dev@)
                &&& dev@.faulty || !all_formed(dev@.media) || dev@.blocks() > usize::MAX
            },
    {
        hide(open_calls);
        hide(settle_calls);
        hide(steps);
        hide(unhurt);
        hide(atomic);
        hide(after_crash);
        hide(kind_found);
        hide(kind_kept);
        hide(file_sure);
        let ghost d0 = dev@;
        proof {
            if all_formed(d0.media) {
                lemma_readable(d0.media);
            }
        }
        let mut vol = match Vol::open(dev, false) {
            Ok(v) => v,
            Err(e) => {
                proof {
                    lemma_gave_up(d0, e.dev@);
                }
                return Err(e);
            },
        };
        let ghost v = vol;
        let ghost s = vol.pgs();
        proof {
            lemma_less_sure(d0, file_sure(d0.media), all_formed(d0.media), v.flushes(), v.since());
            if all_formed(d0.media) {
                v.lemma_came_from(d0.media);
                assert(is_formed(trim(s)));
                lemma_whole_formed(s);
            }
        }
        let r = crate::check::allocator(&mut vol);
        proof {
            v.lemma_dev();
            v.lemma_count();
            lemma_no_more_pages(v.dev(), v.cap() as int, v.pgs().len() as int);
            assert(v.dev().blocks() == d0.blocks()) by {
                reveal(steps);
            }
            lemma_checked_calls(d0, v.dev(), vol.dev(), v.flushes(), v.cap(), v.pgs().len());
            lemma_steps_trans(d0, v.dev(), vol.dev(), any());
            if all_formed(d0.media) {
                lemma_unhurt(d0, v.dev(), vol.dev(), trim(s));
                vol.lemma_kind();
                lemma_found_kept(d0, vol.dev(), vol.flushes(), vol.since());
            }
        }
        let (m, fl, av) = match r {
            Ok(x) => x,
            Err(why) => return Err(NotOpened { why, dev: vol.into_dev() }),
        };
        proof {
            if !d0.faulty || all_formed(d0.media) {
                assert(v.came_from(d0.media));
                vol.lemma_came_from(d0.media);
            }
        }
        let p = Self::fresh(vol, m, fl);
        Ok((p, av))
    }
}

/// Opened, and then only moments that recover what was found.
proof fn lemma_unhurt(d0: DiskState, d1: DiskState, d2: DiskState, s: Pgs)
    requires
        unhurt(d0, d1),
        steps(d1, d2, any()),
        after_crash(d0.media, Some(s)),
        atomic(hist_of(d1.trace), hist_of(d2.trace), s, s),
    ensures
        unhurt(d0, d2),
{
    let (h1, h2) = (hist_of(d1.trace), hist_of(d2.trace));
    assert forall|k: int| d0.trace.len() <= k < d2.trace.len() implies no_new(d0.media, #[trigger] d2.trace[k]) by {
        if k < d1.trace.len() {
            assert(d2.trace.take(d1.trace.len() as int)[k] == d2.trace[k]);
        } else {
            assert(h2[k] == outcomes(d2.trace[k]));
            assert(possible(h2[k]));
            assert forall|r: Option<Pgs>| #[trigger] outcomes(d2.trace[k]).contains(r) implies after_crash(d0.media, r) by {
                assert(h2[k].contains(r));
            }
        }
    }
}

/// Every state a crash at `m` can leave is a committed one, all but what its pages in use hold.
pub open spec fn all_formed(m: Media) -> bool {
    forall|r: Option<Pgs>| #[trigger] after_crash(m, r) ==> r is Some && is_formed(r->0)
}

pub open spec fn is_formed(s: Pgs) -> bool {
    exists|m: Meta, fl: Seq<u64>| #[trigger] formed(s, m, fl)
}

proof fn lemma_no_dirty(m: Map<u64, Seq<u8>>)
    requires
        m.len() == 0,
    ensures
        forall|s: Pgs| #[trigger] working(s, m) == s,
{
    assert(m.dom() =~= Set::empty());
    assert forall|s: Pgs| #[trigger] working(s, m) == s by {
        assert(working(s, m) =~= s);
    }
}

/// A list of the pages writes what they are.
proof fn lemma_drained(ws: Seq<(u64, Arc<Vec<u8>>)>, m: Map<u64, Seq<u8>>, b: int)
    requires
        lists(ws, m),
        0 <= b <= u64::MAX,
    ensures
        last_write(ws, b) == at(m, b),
{
    if last_write(ws, b) is Some {
        lemma_last_write(ws, b);
    } else if m.contains_key(b as u64) {
        let j = choose|j: int| 0 <= j < ws.len() && (#[trigger] ws[j]).0 == b as u64;
        lemma_written(ws, j);
    }
}

proof fn lemma_written(ws: Seq<(u64, Arc<Vec<u8>>)>, j: int)
    requires
        0 <= j < ws.len(),
    ensures
        last_write(ws, ws[j].0 as int) is Some,
    decreases ws.len(),
{
    if ws.last().0 != ws[j].0 {
        assert(ws.drop_last()[j] == ws[j]);
        lemma_written(ws.drop_last(), j);
    }
}

/// Writing page 0 makes a well-formed transaction a well-formed state.
proof fn lemma_formed(w: Pgs, m: Meta, fl: Seq<u64>)
    requires
        alloc_ok(w, m, fl),
    ensures
        formed(w.update(0, Some(meta(m))), m, fl),
        used_map(w.update(0, Some(meta(m))), m, fl) == used_map(w, m, fl),
{
    let s = w.update(0, Some(meta(m)));
    assert forall|i: int| 0 <= i < fl.len() implies #[trigger] free_at(s, m, fl, i) by {
        assert(free_at(w, m, fl, i));
    }
    lemma_used_map(w, m, fl);
    lemma_used_map(s, m, fl);
    assert(used_map(s, m, fl) =~= used_map(w, m, fl));
}

proof fn lemma_push_distinct(fl: Seq<u64>, id: u64, x: u64)
    ensures
        fl.push(id).contains(x) <==> fl.contains(x) || x == id,
{
    assert(fl.push(id).last() == id);
    if fl.contains(x) {
        let i = choose|i: int| 0 <= i < fl.len() && fl[i] == x;
        assert(fl.push(id)[i] == x);
    }
}

proof fn lemma_pop_distinct(fl: Seq<u64>, x: u64)
    requires
        fl.len() > 0,
        forall|i: int, j: int| #![trigger fl[i], fl[j]] 0 <= i < j < fl.len() ==> fl[i] != fl[j],
    ensures
        fl.drop_last().contains(x) <==> fl.contains(x) && x != fl.last(),
{
    if fl.contains(x) && x != fl.last() {
        let i = choose|i: int| 0 <= i < fl.len() && fl[i] == x;
        assert(fl.drop_last()[i] == x);
    }
    if fl.drop_last().contains(x) {
        let i = choose|i: int| 0 <= i < fl.len() - 1 && fl.drop_last()[i] == x;
        assert(fl[i] == x);
        assert(fl[i] != fl[fl.len() - 1]);
    }
}

/// Page `id` put at the head of the free list.
proof fn lemma_freed(w: Pgs, m: Meta, fl: Seq<u64>, id: u64)
    requires
        alloc_ok(w, m, fl),
        used(m, fl, id),
    ensures
        ({
            let (w1, m1, fl1) = (w.update(id as int, Some(link(m.head))), Meta { head: id, ..m }, fl.push(id));
            alloc_ok(w1, m1, fl1) && used_map(w1, m1, fl1) == used_map(w, m, fl).remove(id)
        }),
{
    let (w1, m1, fl1) = (w.update(id as int, Some(link(m.head))), Meta { head: id, ..m }, fl.push(id));
    lemma_link(m.head);
    assert forall|x: u64| #[trigger] used(m1, fl1, x) <==> (used(m, fl, x) && x != id) by {
        lemma_push_distinct(fl, id, x);
    }
    assert forall|i: int| 0 <= i < fl1.len() implies #[trigger] free_at(w1, m1, fl1, i) by {
        if i < fl.len() {
            assert(free_at(w, m, fl, i));
            assert(fl.contains(fl[i]));
        }
    }
    assert forall|i: int, j: int| #![trigger fl1[i], fl1[j]] 0 <= i < j < fl1.len() implies fl1[i] != fl1[j] by {
        assert(fl[i] == fl1[i]);
        assert(fl.contains(fl[i]));
    }
    assert(used_ok(w1, m1, fl1)) by {
        assert forall|x: u64| #[trigger] used(m1, fl1, x) implies (w1[x as int] matches Some(d) && d.len() == PAGE) by {
            assert(used(m, fl, x));
        }
    }
    lemma_used_map(w, m, fl);
    lemma_used_map(w1, m1, fl1);
    assert(used_map(w1, m1, fl1) =~= used_map(w, m, fl).remove(id));
}

impl<D: Disk> PageStore for Pager<D> {
    type Err = DbError;

    /// The committed pages, those a crash returns to, the past, the root, whether the device may fail, the room, and the device.
    type Base = (Pgs, Pgs, History<Pgs>, u64, bool, Room, DiskState);

    open spec fn base(&self) -> (Pgs, Pgs, History<Pgs>, u64, bool, Room, DiskState) {
        (self.pgs(), self.safe(), self.hist(), self.meta().root, self.faulty(), self.room(), self.dev())
    }

    open spec fn faulty(b: (Pgs, Pgs, History<Pgs>, u64, bool, Room, DiskState)) -> bool {
        b.4
    }

    closed spec fn full(&self) -> bool {
        self.fl@.len() == 0 && self.m.hwm >= self.vol.pgs().len()
    }

    open spec fn wf(&self) -> bool {
        self.inv() && !self.dead() && self.lent() is None
    }

    open spec fn pages(&self) -> Map<u64, Seq<u8>> {
        self.live()
    }

    open spec fn reads(&self) -> nat {
        self.ghost_reads()
    }

    open spec fn writes(&self) -> nat {
        self.ghost_writes()
    }

    fn read(&mut self, id: u64) -> (r: Result<Arc<Vec<u8>>, DbError>) {
        self.r = Ghost(self.r@ + 1);
        proof {
            lemma_used_map(self.now(), self.m, self.fl@);
            assert(used(self.m, self.fl@, id));
        }
        self.get(id)
    }

    fn write(&mut self, id: u64, data: Vec<u8>) -> (r: Result<(), DbError>) {
        self.w = Ghost(self.w@ + 1);
        let ghost o = *self;
        let ghost d = data@;
        proof {
            lemma_used_map(o.now(), o.m, o.fl@);
            assert(used(o.m, o.fl@, id));
        }
        self.put(id, data);
        proof {
            lemma_used_map(self.now(), self.m, self.fl@);
            assert forall|i: int| 0 <= i < o.fl@.len() implies #[trigger] free_at(self.now(), self.m, self.fl@, i) by {
                assert(free_at(o.now(), o.m, o.fl@, i));
                assert(o.fl@.contains(o.fl@[i]));
            }
            assert(self.live() =~= o.live().insert(id, d));
        }
        Ok(())
    }

    fn alloc(&mut self) -> (r: Result<u64, DbError>) {
        self.w = Ghost(self.w@ + 1);
        let ghost o = *self;
        let ghost fl = o.fl@;
        let mut z: Vec<u8> = Vec::with_capacity(PAGE);
        fill(&mut z);
        assert(z@.len() == PAGE);
        let id = self.m.head;
        if id != 0 {
            let ghost n = fl.len() as int - 1;
            let ghost next: u64 = if n == 0 { 0 } else { fl[n - 1] };
            proof {
                assert(fl[n] == id);
                assert(free_at(o.now(), o.m, fl, n));
            }
            let d = self.get(id)?;
            proof {
                lemma_link(next);
            }
            self.m.head = read_le64(&d, 0, Ghost(next));
            self.fl = Ghost(fl.drop_last());
            self.put(id, z);
            proof {
                assert forall|x: u64| used(self.m, self.fl@, x) <==> (used(o.m, fl, x) || x == id) by {
                    lemma_pop_distinct(fl, x);
                    assert(fl.contains(id));
                }
                assert forall|i: int| 0 <= i < self.fl@.len() implies #[trigger] free_at(self.now(), self.m, self.fl@, i) by {
                    assert(free_at(o.now(), o.m, fl, i));
                    assert(fl[i] != fl[n]);
                }
            }
        } else {
            let id = self.m.hwm;
            proof {
                if fl.len() > 0 {
                    assert(free_at(o.now(), o.m, fl, fl.len() - 1));
                }
                assert(fl =~= Seq::empty());
            }
            if id >= self.vol.len() as u64 {
                return Err(DbError::Full);
            }
            self.m.hwm = id + 1;
            self.put(id, z);
            proof {
                assert forall|x: u64| used(self.m, self.fl@, x) <==> (used(o.m, fl, x) || x == id) by {}
            }
        }
        let id = if id != 0 { id } else { self.m.hwm - 1 };
        proof {
            assert forall|x: u64| #[trigger] used(self.m, self.fl@, x) implies (self.now()[x as int] matches Some(d) && d.len() == PAGE) by {
                assert(used(o.m, fl, x) || x == id);
            }
            lemma_used_map(o.now(), o.m, fl);
            lemma_used_map(self.now(), self.m, self.fl@);
            assert(self.live() =~= o.live().insert(id, self.live()[id]));
        }
        Ok(id)
    }

    fn free(&mut self, id: u64) -> (r: Result<(), DbError>) {
        self.w = Ghost(self.w@ + 1);
        let d = link_of(self.m.head);
        proof {
            lemma_used_map(self.now(), self.m, self.fl@);
            lemma_freed(self.now(), self.m, self.fl@, id);
        }
        self.put(id, d);
        self.m.head = id;
        self.fl = Ghost(self.fl@.push(id));
        Ok(())
    }
}

/// The committed pages, to be read only: every mutating call fails and changes nothing. `reads()` counts pages read, each at
/// most one read of the device.
pub struct Reader<'a, D: Disk> {
    p: &'a Pager<D>,
    /// The page read last, 0 before the first.
    last: u64,
    r: Ghost<nat>,
    w: Ghost<nat>,
}

impl<'a, D: Disk> Reader<'a, D> {
    pub fn new(p: &'a Pager<D>) -> (r: Self)
        requires
            p.inv(),
            !p.dead(),
        ensures
            r.wf(),
            r.pages() == p.live(),
            r.reads() == 0,
            r.base() == (p.faulty() || p.lent() is Some),
    {
        Reader { p, last: 0, r: Ghost(0), w: Ghost(0) }
    }

    /// Where whoever read through this has come to.
    pub fn last(&self) -> u64 {
        self.last
    }
}

impl<'a, D: Disk> PageStore for Reader<'a, D> {
    type Err = DbError;

    /// Whether the device may fail, or is lent.
    type Base = bool;

    closed spec fn base(&self) -> bool {
        self.p.faulty() || self.p.lent() is Some
    }

    open spec fn faulty(b: bool) -> bool {
        b
    }

    closed spec fn wf(&self) -> bool {
        self.p.inv() && !self.p.dead()
    }

    closed spec fn pages(&self) -> Map<u64, Seq<u8>> {
        self.p.live()
    }

    closed spec fn reads(&self) -> nat {
        self.r@
    }

    closed spec fn writes(&self) -> nat {
        self.w@
    }

    /// Nothing can be allocated in what is only read.
    open spec fn full(&self) -> bool {
        true
    }

    fn read(&mut self, id: u64) -> (r: Result<Arc<Vec<u8>>, DbError>) {
        self.r = Ghost(self.r@ + 1);
        proof {
            lemma_used_map(self.p.now(), self.p.m, self.p.fl@);
            assert(used(self.p.m, self.p.fl@, id));
        }
        self.last = id;
        self.p.get(id)
    }

    fn write(&mut self, id: u64, data: Vec<u8>) -> (r: Result<(), DbError>) {
        self.w = Ghost(self.w@ + 1);
        Err(DbError::Read(Place::Unsaid))
    }

    fn alloc(&mut self) -> (r: Result<u64, DbError>) {
        self.w = Ghost(self.w@ + 1);
        Err(DbError::Read(Place::Unsaid))
    }

    fn free(&mut self, id: u64) -> (r: Result<(), DbError>) {
        self.w = Ghost(self.w@ + 1);
        Err(DbError::Read(Place::Unsaid))
    }
}

} // verus!
