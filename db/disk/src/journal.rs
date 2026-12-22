//! Two logs used in turn, each on half of a part, so that a log can be replaced by one that starts with something else, atomically
//! (`Journal::turn`): the new one is written into the half not in use, all in one append, and then the old one is emptied. The first record of
//! a log, its root, names its generation. If a crash leaves two logs, that of the later generation counts.
//!
//! A crash meanwhile can leave torn flags, which a drive may read this way once and that way later. So `open` only finds the records;
//! whoever opens a journal then has it copied, by `turn`, to where every flag is whole.
#[allow(unused_imports)]
use crate::disk::*;
#[allow(unused_imports)]
use crate::log::*;
use crate::part::*;
use crate::wal::*;
use vstd::prelude::*;

verus! {

/// The generation after `g`: from 1 to 2^31 - 1, and again from 1.
pub open spec fn next(g: u32) -> u32 {
    if g >= 0x7fff_ffff {
        1
    } else {
        (g + 1) as u32
    }
}

pub fn next_exec(g: u32) -> (r: u32)
    ensures
        r == next(g),
        1 <= r <= 0x7fff_ffff,
{
    if g >= 0x7fff_ffff {
        1
    } else {
        g + 1
    }
}

// --- two logs ---

/// Read so, log `x` is the one that counts, not `y`.
pub open spec fn beats(x: Image, y: Image) -> bool {
    starts(x) && (empties(y) || gen_in(x) == next(gen_in(y)))
}

/// Recovery succeeds whichever way it reads torn flags.
pub open spec fn pair_good(x: Image, y: Image) -> bool {
    &&& good(x) && good(y)
    &&& !(empties(x) && empties(y))
    &&& starts(x) && starts(y) ==> gen_in(x) == next(gen_in(y)) || gen_in(y) == next(gen_in(x))
    &&& beats(x, y) ==> full(x)
    &&& beats(y, x) ==> full(y)
}

/// Recovery may yield `rs`.
pub open spec fn pair_reads(x: Image, y: Image, rs: Records) -> bool {
    beats(x, y) && gives(x, rs) || beats(y, x) && gives(y, rs)
}

proof fn lemma_no_two(g: u32)
    ensures
        g != next(next(g)),
        g != next(g),
{
}

/// A log given its records by `wal_turns`.
proof fn lemma_gives(x: Image, a: Records, b: Records)
    requires
        wal_yields(x, a, b),
    ensures
        forall|rs: Records| #[trigger] gives(x, rs) ==> rs == a || rs == b,
        a.len() > 0 && b.len() > 0 ==> !empties(x),
{
    assert forall|rs: Records| #[trigger] gives(x, rs) implies rs == a || rs == b by {
        assert(recovers(x, rs));
    }
    if empties(x) {
        lemma_may_be_empty(x);
    }
}

/// While the log in use grows.
proof fn lemma_pair_sync(x: Image, y: Image, a: Records, b: Records, g: u32)
    requires
        wal_turns(x, a, b, g),
        a.len() > 0,
        b.len() > 0,
        good(y),
        off_at(y, 0),
    ensures
        pair_good(x, y),
        forall|rs: Records| #[trigger] pair_reads(x, y, rs) ==> rs == a || rs == b,
{
    lemma_gives(x, a, b);
}

proof fn lemma_pair_alone(x: Image, y: Image)
    requires
        good(x),
        full(x),
        on_at(x, 0),
        good(y),
        off_at(y, 0),
    ensures
        pair_good(x, y),
        forall|rs: Records| #[trigger] pair_reads(x, y, rs) == gives(x, rs),
{
}

/// While the new log is written, with the old one `x` there.
proof fn lemma_pair_new(x: Image, y: Image, new: Records, g: u32)
    requires
        good(x),
        full(x),
        on_at(x, 0),
        gen_in(x) == g,
        wal_turns(y, Seq::empty(), new, next(g)),
    ensures
        pair_good(x, y),
        forall|rs: Records| #[trigger] pair_reads(x, y, rs) ==> rs == new || gives(x, rs),
{
    lemma_gives(y, Seq::empty(), new);
    lemma_no_two(g);
    assert forall|rs: Records| #[trigger] pair_reads(x, y, rs) implies rs == new || gives(x, rs) by {
        if gives(y, rs) {
            assert(rs.len() > 0);
        }
    }
}

/// While the old one is emptied.
proof fn lemma_pair_old(x: Image, y: Image, new: Records, g: u32)
    requires
        good(x),
        starts(x) ==> gen_in(x) == g,
        wal_yields(y, new, new),
        full(y),
        on_at(y, 0),
        gen_in(y) == next(g),
    ensures
        pair_good(x, y),
        forall|rs: Records| #[trigger] pair_reads(x, y, rs) ==> rs == new,
{
    lemma_gives(y, new, new);
    lemma_no_two(g);
}

/// While the log that counts, `x`, is pinned: `x1` is what is there now, `w` what was there if it can now be read as empty.
proof fn lemma_pair_pin(x: Image, y: Image, x1: Image, w: Image)
    requires
        fades(x, x1),
        pair_good(x, y),
        empties(x1) ==> empties(w) && pair_good(w, y),
    ensures
        pair_good(x1, y),
        forall|rs: Records| #[trigger] pair_reads(x1, y, rs) ==> pair_reads(x, y, rs) || empties(x1) && pair_reads(w, y, rs),
{
}

/// While the other, `y`, is then emptied; `v` is one way to read `y` that `x` beats.
proof fn lemma_pair_wipe(x: Image, y: Image, v: Image, x1: Image, y1: Image)
    requires
        fades(x, x1),
        fades(y, y1),
        on_at(x1, 0),
        pair_good(x, y),
        pair_good(x, v),
        starts(x) ==> beats(x, v),
    ensures
        full(x1),
        pair_good(x1, y1),
        forall|rs: Records| #[trigger] pair_reads(x1, y1, rs) ==> pair_reads(x, y, rs) || pair_reads(x, v, rs),
{
}

// --- the journal in an image ---

/// Half `s` of a part of `n` blocks.
pub open spec fn side(n: nat, s: bool) -> Part {
    Part {
        lo: if s {
            (n / 2) as u64
        } else {
            0
        },
        n: (n / 2) as u64,
    }
}

pub open spec fn half(img: Image, s: bool) -> Image {
    side(img.len(), s).cut(img)
}

/// Half `s` of `p`.
pub open spec fn sub(p: Part, s: bool) -> Part {
    Part { lo: (p.lo + side(p.n as nat, s).lo) as u64, n: p.n / 2 }
}

/// The half beside it.
pub open spec fn other(p: Part, s: bool) -> Part {
    sub(p, !s)
}

/// Recovery of `img` succeeds.
pub open spec fn journal_good(img: Image) -> bool {
    pair_good(half(img, false), half(img, true))
}

/// Recovery of `img` may yield `rs`.
pub open spec fn journal_reads(img: Image, rs: Records) -> bool {
    pair_reads(half(img, false), half(img, true), rs)
}

/// Recovery succeeds and yields `a` or `b`.
pub open spec fn journal_yields(img: Image, a: Records, b: Records) -> bool {
    &&& journal_good(img)
    &&& forall|rs: Records| #[trigger] journal_reads(img, rs) ==> rs == a || rs == b
}

/// Whatever a crash at `m` leaves, recovery succeeds.
pub open spec fn journal_sure(m: Media) -> bool {
    forall|img: Image| #[trigger] m.crash_image(img) ==> journal_good(img)
}

/// After a crash at `m` recovery may yield `rs`.
pub open spec fn journal_could(m: Media, rs: Records) -> bool {
    exists|base: Image| #[trigger] m.crash_image(base) && journal_reads(base, rs)
}

/// Recovery succeeds and yields `new`, or what it could after a crash at `m`.
pub open spec fn journal_turns(m: Media, new: Records) -> spec_fn(Image) -> bool {
    |img: Image| journal_good(img) && forall|rs: Records| #[trigger] journal_reads(img, rs) ==> rs == new || journal_could(m, rs)
}

/// Recovery succeeds and yields what it could after a crash at `m`.
pub open spec fn journal_reopens(m: Media) -> spec_fn(Image) -> bool {
    |img: Image| journal_good(img) && forall|rs: Records| #[trigger] journal_reads(img, rs) ==> journal_could(m, rs)
}

/// A part that can hold a journal.
pub open spec fn even(p: Part) -> bool {
    6 <= p.n <= u32::MAX && p.n % 2 == 0 && p.lo + p.n <= u64::MAX
}

/// Either half can be named first.
pub proof fn lemma_sides(img: Image, s: bool)
    ensures
        journal_good(img) == pair_good(half(img, s), half(img, !s)),
        forall|rs: Records| #[trigger] journal_reads(img, rs) == pair_reads(half(img, s), half(img, !s), rs),
{
}

/// Recovery that succeeds yields something.
pub proof fn lemma_journal_reads(img: Image) -> (rs: Records)
    requires
        journal_good(img),
    ensures
        journal_reads(img, rs),
        rs.len() > 0,
{
    let s = !beats(half(img, false), half(img, true));
    let (x, y) = (half(img, s), half(img, !s));
    lemma_sides(img, s);
    assert(beats(x, y));
    let ps = lemma_good_holds(x);
    assert(tells(ps));
    let rs = choose|rs: Records| #[trigger] stores(ps, rs) && rs.len() > 0;
    assert(gives(x, rs));
    rs
}

/// The halves of what a crash leaves of the whole, and what a crash leaves of the halves together.
proof fn lemma_halves(p: Part, m: Media, s: bool)
    requires
        even(p),
        p.lo + p.n <= m.may.len(),
    ensures
        forall|img: Image| #[trigger] p.of(m).crash_image(img) ==> sub(p, s).of(m).crash_image(half(img, s)),
{
    let h = sub(p, s);
    assert forall|img: Image| #[trigger] p.of(m).crash_image(img) implies h.of(m).crash_image(half(img, s)) by {
        let x = half(img, s);
        assert forall|b: int| 0 <= b < x.len() implies block_image(h.of(m).may[b], #[trigger] x[b]) by {
            assert(block_image(p.of(m).may[b + side(p.n as nat, s).lo], img[b + side(p.n as nat, s).lo]));
        }
    }
}

proof fn lemma_joint(p: Part, m: Media, s: bool, x: Image, y: Image) -> (img: Image)
    requires
        even(p),
        p.lo + p.n <= m.may.len(),
        sub(p, s).of(m).crash_image(x),
        sub(p, !s).of(m).crash_image(y),
    ensures
        p.of(m).crash_image(img),
        half(img, s) == x,
        half(img, !s) == y,
{
    let img = if s {
        y + x
    } else {
        x + y
    };
    let h = (p.n / 2) as int;
    assert(half(img, s) =~= x);
    assert(half(img, !s) =~= y);
    assert forall|b: int| 0 <= b < img.len() implies block_image(p.of(m).may[b], #[trigger] img[b]) by {
        if (b < h) == s {
            let c = if b < h {
                b
            } else {
                b - h
            };
            assert(block_image(sub(p, !s).of(m).may[c], y[c]));
        } else {
            let c = if b < h {
                b
            } else {
                b - h
            };
            assert(block_image(sub(p, s).of(m).may[c], x[c]));
        }
    }
    img
}

/// Work on one half was work on the part, which leaves in the other half what there was.
proof fn lemma_half_steps(p: Part, s: bool, a: DiskState, b: DiskState, q: spec_fn(Image) -> bool, r: spec_fn(Image) -> bool)
    requires
        even(p),
        p.ready(a),
        sub(p, s).steps(a, b, q),
        forall|img: Image| #[trigger] q(half(img, s)) && img.len() == p.n && sub(p, !s).on(a).crash_image(half(img, !s)) ==> r(img),
    ensures
        p.steps(a, b, r),
{
    let h = sub(p, s);
    let o = sub(p, !s);
    let i = h.within_part(p);
    let k = side(p.n as nat, s);
    assert(i == k);
    let u = |img: Image| q(k.cut(img)) && img.len() == p.n && o.on(a).crash_image(half(img, !s));
    assert forall|img: Image| #[trigger] q(i.cut(img)) && i.beside(p.on(a), img) implies r(img) by {
        assert(half(img, s) == i.cut(img));
        let y = half(img, !s);
        assert forall|b: int| 0 <= b < y.len() implies block_image(o.on(a).may[b], #[trigger] y[b]) by {
            assert(block_image(p.on(a).may[b + side(p.n as nat, !s).lo], img[b + side(p.n as nat, !s).lo]));
        }
    }
    h.lemma_widen(p, a, b, q, r);
}

/// The other half is calm meanwhile.
proof fn lemma_half_calm(p: Part, s: bool, a: DiskState, b: DiskState, q: spec_fn(Image) -> bool)
    requires
        even(p),
        p.ready(a),
        sub(p, s).steps(a, b, q),
        !b.dead,
    ensures
        sub(p, !s).calm(a, b),
        p.ready(b),
{
    sub(p, s).lemma_apart(sub(p, !s), a, b);
}

// --- code ---

/// A journal on its part of a device.
pub struct Journal {
    part: Part,
    /// The half in use.
    s: bool,
    /// The log there; none if it was only read, or there is nothing yet.
    main: Option<Wal>,
    /// The empty log on the other half.
    spare: Wal,
    /// The generation of the log in use.
    gen: u32,
    found: Ghost<Records>,
    /// Recovery was sure to succeed.
    sure: Ghost<bool>,
}

/// Every reading of the log is one of generation `g`, and a good one.
spec fn firm_log(m: Media, g: u32) -> bool {
    forall|x: Image| #[trigger] m.crash_image(x) ==> good(x) && full(x) && on_at(x, 0) && gen_in(x) == g
}

impl Journal {
    pub closed spec fn inv(&self, d: DiskState) -> bool {
        &&& even(self.part)
        &&& self.spare.part() == sub(self.part, !self.s)
        &&& self.spare.inv(d)
        &&& self.main matches Some(w) ==> {
            &&& w.part() == sub(self.part, self.s)
            &&& w.inv(d)
            &&& self.sure@
        }
        &&& !d.dead ==> {
            &&& self.part.ready(d)
            &&& self.spare@.synced.len() == 0
            &&& self.spare@.buffered.len() == 0
            &&& self.main matches Some(w) ==> w@.synced.len() > 0 && w.gen() == self.gen
            &&& self.main is None && self.sure@ ==> firm_log(sub(self.part, self.s).on(d), self.gen)
        }
    }

    pub closed spec fn part(&self) -> Part {
        self.part
    }

    /// The log is one this journal wrote, so it can grow. After `open` or `create` it cannot before a `turn`.
    pub closed spec fn settled(&self) -> bool {
        self.main is Some
    }

    /// What a crash leaves is known: after `open`, if recovery was sure to succeed; once `settled`, always.
    pub closed spec fn sure(&self) -> bool {
        self.sure@
    }

    pub closed spec fn gen(&self) -> u32 {
        self.gen
    }

    /// The records, the root first.
    pub closed spec fn view(&self) -> WalView {
        match self.main {
            Some(w) => w@,
            None => WalView { synced: self.found@, buffered: Seq::empty() },
        }
    }

    /// Blocks not yet used by synced records.
    pub closed spec fn room(&self) -> int {
        match self.main {
            Some(w) => w.room(),
            None => 0,
        }
    }

    /// Blocks each log has for records.
    pub open spec fn cap(&self) -> int {
        blocks_of((self.part().n / 2) as int) - 1
    }

    pub fn part_exec(&self) -> (r: Part)
        ensures
            r == self.part(),
    {
        self.part
    }

    pub fn gen_exec(&self) -> (g: u32)
        ensures
            g == self.gen(),
    {
        self.gen
    }

    pub proof fn lemma_part(&self, d: DiskState)
        requires
            self.inv(d),
        ensures
            even(self.part()),
            self.settled() ==> self.sure(),
            !d.dead ==> self.part().ready(d),
            !d.dead && self.settled() ==> self@.synced.len() > 0,
            !d.dead && self.settled() ==> self.room() <= self.cap(),
    {
        if !d.dead && self.main is Some {
            self.main->Some_0.lemma_room(d);
        }
    }

    /// All records, synced and buffered, fit in the blocks of a log.
    pub proof fn lemma_size(&self, d: DiskState)
        requires
            self.inv(d),
            !d.dead,
            self.settled(),
        ensures
            encode(self@.synced + self@.buffered).len() == encode(self@.synced).len() + encode(self@.buffered).len(),
            encode(self@.synced + self@.buffered).len() <= DATA * self.cap(),
    {
        self.main->Some_0.lemma_size(d);
    }

    /// What is done elsewhere on the device does not touch the journal.
    pub proof fn lemma_calm(&self, a: DiskState, b: DiskState)
        requires
            self.inv(a),
            !a.dead,
            b.dead || self.part().calm(a, b),
        ensures
            self.inv(b),
    {
        let (h, o) = (sub(self.part, self.s), sub(self.part, !self.s));
        if !b.dead {
            assert(h.calm(a, b)) by {
                assert(h.on(b).cur =~= h.on(a).cur) by {
                    assert forall|x: int| 0 <= x < h.n implies h.on(b).cur[x] == h.on(a).cur[x] by {
                        assert(self.part.on(b).cur[h.lo - self.part.lo + x] == self.part.on(a).cur[h.lo - self.part.lo + x]);
                    }
                }
                assert(h.on(b).loose =~= h.on(a).loose) by {
                    assert forall|x: int| 0 <= x < h.n implies h.on(b).loose[x] == h.on(a).loose[x] by {
                        assert(self.part.on(b).loose[h.lo - self.part.lo + x] == self.part.on(a).loose[h.lo - self.part.lo + x]);
                    }
                }
                assert forall|x: int| h.has(x) implies #[trigger] tamer(a.media, b.media, x) by {
                    assert(self.part.has(x));
                }
            }
            assert(o.calm(a, b)) by {
                assert(o.on(b).cur =~= o.on(a).cur) by {
                    assert forall|x: int| 0 <= x < o.n implies o.on(b).cur[x] == o.on(a).cur[x] by {
                        assert(self.part.on(b).cur[o.lo - self.part.lo + x] == self.part.on(a).cur[o.lo - self.part.lo + x]);
                    }
                }
                assert(o.on(b).loose =~= o.on(a).loose) by {
                    assert forall|x: int| 0 <= x < o.n implies o.on(b).loose[x] == o.on(a).loose[x] by {
                        assert(self.part.on(b).loose[o.lo - self.part.lo + x] == self.part.on(a).loose[o.lo - self.part.lo + x]);
                    }
                }
                assert forall|x: int| o.has(x) implies #[trigger] tamer(a.media, b.media, x) by {
                    assert(self.part.has(x));
                }
            }
            h.lemma_calm_image(a, b);
        }
        self.spare.lemma_calm(a, b);
        if let Some(w) = self.main {
            w.lemma_calm(a, b);
        }
    }

    /// What is known of the log in use.
    proof fn lemma_main(&self, d: DiskState)
        requires
            self.inv(d),
            !d.dead,
            self.sure(),
        ensures
            firm_log(sub(self.part, self.s).on(d), self.gen),
    {
        if let Some(w) = self.main {
            w.lemma_quiet(d);
            assert forall|x: Image| #[trigger] sub(self.part, self.s).on(d).crash_image(x) implies good(x) && full(x) && on_at(x, 0) && gen_in(x)
                == self.gen by {
                assert(wal_yields(x, w@.synced, w@.synced));
            }
        }
    }

    /// Between operations a crash loses the buffered records and nothing else.
    pub proof fn lemma_quiet(&self, d: DiskState)
        requires
            self.inv(d),
            !d.dead,
            self.sure(),
        ensures
            self.part().ready(d),
            journal_sure(self.part().on(d)),
            self.settled() ==> forall|img: Image| #[trigger]
                self.part().on(d).crash_image(img) ==> journal_yields(img, self@.synced, self@.synced),
    {
        hide(pair_good);
        hide(pair_reads);
        hide(good);
        hide(full);
        hide(on_at);
        hide(off_at);
        let (p, s) = (self.part, self.s);
        self.lemma_main(d);
        self.spare.lemma_quiet(d);
        lemma_halves(p, d.media, s);
        lemma_halves(p, d.media, !s);
        assert forall|img: Image| #[trigger] p.on(d).crash_image(img) implies journal_good(img) && (self.settled() ==> journal_yields(
            img,
            self@.synced,
            self@.synced,
        )) by {
            let (x, y) = (half(img, s), half(img, !s));
            lemma_sides(img, s);
            assert(sub(p, s).on(d).crash_image(x));
            assert(sub(p, !s).on(d).crash_image(y));
            assert(wal_yields(y, self.spare@.synced, self.spare@.synced));
            assert(off_at(y, 0));
            if let Some(w) = self.main {
                w.lemma_quiet(d);
                lemma_pair_sync(x, y, w@.synced, w@.synced, self.gen);
            } else {
                lemma_pair_alone(x, y);
            }
        }
    }

    /// The block whose flag let in the last records.
    pub closed spec fn hinge(&self) -> int {
        match self.main {
            Some(w) => side(self.part.n as nat, self.s).lo + w.hinge(),
            None => 0,
        }
    }

    /// `x` differs from what the log has in that block at most in the flag.
    pub closed spec fn unflagged(&self, x: Seq<u8>) -> bool {
        self.main matches Some(w) && w.unflagged(x)
    }

    /// If the last write of that block was lost, so that its flag still says that the log ends there, recovery nevertheless finds every
    /// record, and nothing else.
    pub proof fn lemma_lost(&self, d: DiskState, img: Image, x: Seq<u8>)
        requires
            self.inv(d),
            !d.dead,
            self.settled(),
            self.part().on(d).crash_image(img),
            self.unflagged(x),
        ensures
            0 <= self.hinge() < self.part().n,
            journal_yields(img.update(self.hinge(), x), self@.synced, self@.synced),
    {
        hide(pair_good);
        hide(pair_reads);
        hide(good);
        hide(full);
        hide(on_at);
        hide(off_at);
        hide(wal_turns);
        let (p, s, w) = (self.part, self.s, self.main->Some_0);
        let j = img.update(self.hinge(), x);
        self.spare.lemma_quiet(d);
        lemma_halves(p, d.media, s);
        lemma_halves(p, d.media, !s);
        let (u, y) = (half(img, s), half(img, !s));
        assert(sub(p, s).on(d).crash_image(u));
        assert(sub(p, !s).on(d).crash_image(y));
        w.lemma_lost(d, u, x);
        assert(half(j, s) =~= u.update(w.hinge(), x));
        assert(half(j, !s) =~= y);
        lemma_sides(j, s);
        assert(wal_yields(y, self.spare@.synced, self.spare@.synced));
        assert(off_at(y, 0));
        lemma_pair_sync(half(j, s), y, w@.synced, w@.synced, self.gen);
    }

    /// Room for two empty logs. There is no journal before the first `turn`.
    pub fn create<D: Disk>(part: Part, dev: &mut D) -> (r: Result<Journal, IoError>)
        requires
            part.ready(old(dev)@),
            even(part),
        ensures
            part.steps(old(dev)@, final(dev)@, any()),
            final(dev)@.dead == (r is Err),
            r matches Ok(j) ==> j.inv(final(dev)@) && j.part() == part && !j.settled() && !j.sure() && j.gen() == 0,
            r is Err ==> old(dev)@.faulty,
    {
        let h = part.n / 2;
        let ghost d0 = dev@;
        let r = Wal::create(Part { lo: part.lo, n: h }, dev);
        proof {
            lemma_half_steps(part, false, d0, dev@, any(), any());
        }
        r?;
        let ghost d1 = dev@;
        let r = Wal::create(Part { lo: part.lo + h, n: h }, dev);
        proof {
            lemma_half_steps(part, true, d1, dev@, any(), any());
            part.lemma_steps_trans(d0, d1, dev@, any());
        }
        let spare = r?;
        Ok(Journal { part, s: false, main: None, spare, gen: 0, found: Ghost(Seq::empty()), sure: Ghost(false) })
    }

    /// Finds the records: in which half, the generation of the log there, and, if recovery is sure, one way to read both halves
    /// that gives them.
    fn look<D: Disk>(part: Part, dev: &D) -> (r: Result<(bool, u32, Vec<Vec<u8>>, Ghost<Image>, Ghost<Image>), WalError>)
        requires
            part.ready(dev@),
            even(part),
        ensures
            r matches Ok((s, gen, recs, u, v)) ==> {
                let rs = recs@.map_values(|x: Vec<u8>| x@);
                &&& rs.len() > 0
                &&& encode(rs).len() <= DATA * (blocks_of((part.n / 2) as int) - 1)
                &&& journal_sure(part.on(dev@)) || !dev@.faulty ==> {
                    &&& journal_could(part.on(dev@), rs)
                    &&& sub(part, s).on(dev@).crash_image(u@)
                    &&& sub(part, !s).on(dev@).crash_image(v@)
                    &&& beats(u@, v@)
                    &&& gen_in(u@) == gen
                }
            },
            r matches Err(e) ==> {
                &&& !(e is Full)
                &&& e is Io ==> dev@.faulty
                &&& e is Corrupt ==> dev@.faulty || !journal_sure(part.on(dev@))
            },
    {
        hide(pair_good);
        hide(pair_reads);
        hide(good);
        hide(holds);
        let h = part.n / 2;
        let (lo, hi) = (Part { lo: part.lo, n: h }, Part { lo: part.lo + h, n: h });
        let ghost d0 = dev@;
        let ghost m = part.on(d0);
        let ghost all = journal_sure(m);
        proof {
            lemma_half_sure(part, d0);
            assert(lo == sub(part, false));
            assert(hi == sub(part, true));
        }
        let a = match Log::scan(lo, dev) {
            Ok(a) => a,
            Err(LogError::Io) => return Err(WalError::Io),
            Err(LogError::Corrupt) => return Err(WalError::Corrupt),
        };
        let b = match Log::scan(hi, dev) {
            Ok(b) => b,
            Err(LogError::Io) => return Err(WalError::Io),
            Err(LogError::Corrupt) => return Err(WalError::Corrupt),
        };
        let ghost pa = a@.map_values(|x: Vec<u8>| x@);
        let ghost pb = b@.map_values(|x: Vec<u8>| x@);
        let s = match choose_half(&a, &b) {
            Some(s) => s,
            None => {
                proof {
                    if all {
                        let u = choose|u: Image| #[trigger] lo.on(d0).crash_image(u) && holds(u, pa);
                        let v = choose|v: Image| #[trigger] hi.on(d0).crash_image(v) && holds(v, pb);
                        lemma_half_pairs(part, d0, false, u, v);
                        lemma_begins(u, pa);
                        lemma_begins(v, pb);
                        reveal(pair_good);
                    }
                }
                return Err(WalError::Corrupt);
            },
        };
        let ghost (ps, po) = if s { (pb, pa) } else { (pa, pb) };
        let (win, lose) = if s { (b, a) } else { (a, b) };
        let (wp, lp) = if s { (hi, lo) } else { (lo, hi) };
        let ghost known = all || !d0.faulty;
        // one way to read what is there
        let ghost u = choose|u: Image| #[trigger] wp.on(d0).crash_image(u) && holds(u, ps);
        let ghost v = choose|v: Image| #[trigger] lp.on(d0).crash_image(v) && holds(v, po);
        proof {
            if known {
                lemma_begins(u, ps);
                lemma_begins(v, po);
                assert(beats(u, v));
                if all {
                    lemma_half_pairs(part, d0, s, u, v);
                    reveal(pair_good);
                    assert(tells(ps));
                }
            }
        }
        let recs = match records_in(&win) {
            Some(r) => r,
            None => {
                return Err(WalError::Corrupt);
            },
        };
        let ghost rs = recs@.map_values(|x: Vec<u8>| x@);
        if recs.len() == 0 {
            proof {
                if all {
                    let r2 = choose|r2: Records| #[trigger] stores(ps, r2) && r2.len() > 0;
                    lemma_one_reading(ps, r2, rs);
                }
            }
            return Err(WalError::Corrupt);
        }
        let gen = first_gen(&win);
        proof {
            assert forall|i: int| 0 <= i < ps.len() implies (#[trigger] ps[i]).len() <= DATA by {
                assert(win@[i]@.len() <= DATA);
            }
            lemma_stored_len(ps, rs);
            assert(DATA * ps.len() <= DATA * (blocks_of(h as int) - 1)) by (nonlinear_arith)
                requires
                    ps.len() <= blocks_of(h as int) - 1,
            ;
            if known {
                assert(gives(u, rs));
                let img = lemma_joint(part, d0.media, s, u, v);
                lemma_sides(img, s);
                assert(pair_reads(u, v, rs)) by {
                    reveal(pair_reads);
                }
                assert(journal_could(m, rs));
            }
        }
        Ok((s, gen, recs, Ghost(u), Ghost(v)))
    }

    /// Finds the records. `sure` says whatever a crash left is recovered; then a crash meanwhile changes nothing, and one later
    /// only leaves less to choose from.
    pub fn open<D: Disk>(part: Part, dev: &mut D) -> (r: Result<(Journal, Vec<Vec<u8>>), WalError>)
        requires
            part.ready(old(dev)@),
            even(part),
        ensures
            part.steps(old(dev)@, final(dev)@, any()),
            final(dev)@.dead ==> r is Err,
            calls(old(dev)@, final(dev)@) <= 5,
            journal_sure(part.on(old(dev)@)) ==> part.steps(old(dev)@, final(dev)@, journal_reopens(part.on(old(dev)@))),
            r matches Ok((j, recs)) ==> {
                let rs = recs@.map_values(|x: Vec<u8>| x@);
                &&& j.inv(final(dev)@)
                &&& j.part() == part
                &&& !j.settled()
                &&& j.sure() == journal_sure(part.on(old(dev)@))
                &&& j@.synced == rs
                &&& j@.buffered.len() == 0
                &&& rs.len() > 0
                &&& encode(rs).len() <= DATA * (blocks_of((part.n / 2) as int) - 1)
                &&& j.sure() || !old(dev)@.faulty ==> journal_could(part.on(old(dev)@), rs)
                &&& j.sure() ==> forall|img: Image| #[trigger]
                    part.on(final(dev)@).crash_image(img) ==> journal_reopens(part.on(old(dev)@))(img)
            },
            r matches Err(e) ==> {
                &&& !(e is Full)
                &&& e is Io ==> old(dev)@.faulty
                &&& e is Corrupt ==> old(dev)@.faulty || !journal_sure(part.on(old(dev)@))
            },
    {
        hide(pair_good);
        hide(pair_reads);
        hide(journal_reopens);
        let ghost d0 = dev@;
        let ghost m = part.on(d0);
        let ghost all = journal_sure(m);
        let ghost q = journal_reopens(m);
        proof {
            part.lemma_steps_refl(d0, any());
            part.lemma_steps_refl(d0, q);
            lemma_half_sure(part, d0);
        }
        let (s, gen, recs, Ghost(u), Ghost(v)) = Self::look(part, dev)?;
        let ghost rs = recs@.map_values(|x: Vec<u8>| x@);
        let h = part.n / 2;
        let (wp, lp) = if s {
            (Part { lo: part.lo + h, n: h }, Part { lo: part.lo, n: h })
        } else {
            (Part { lo: part.lo, n: h }, Part { lo: part.lo + h, n: h })
        };
        assert(wp == sub(part, s) && lp == sub(part, !s));
        assert(!!s == s);
        // what was read becomes certain, and what was not goes
        let r = Log::pin(wp, dev);
        let ghost d1 = dev@;
        proof {
            lemma_half_steps(part, s, d0, d1, any(), any());
            if all {
                lemma_open_pin(part, s, d0, d1, u);
            }
        }
        if r.is_err() {
            return Err(WalError::Io);
        }
        proof {
            lemma_half_calm(part, s, d0, d1, any());
        }
        let r = Wal::create(lp, dev);
        let ghost d2 = dev@;
        proof {
            lemma_half_steps(part, !s, d1, d2, any(), any());
            part.lemma_steps_trans(d0, d1, d2, any());
            if all {
                lemma_open_wipe(part, s, d0, d1, d2, u, v);
                part.lemma_steps_trans(d0, d1, d2, q);
            }
        }
        let spare = match r {
            Ok(w) => w,
            Err(_) => return Err(WalError::Io),
        };
        proof {
            lemma_half_calm(part, !s, d1, d2, any());
            if all {
                wp.lemma_calm_image(d1, d2);
                lemma_open_firm(part, s, d0, d1, u, v);
                assert forall|img: Image| #[trigger] part.on(d2).crash_image(img) implies q(img) by {
                    assert(part.of(d2.trace.last()).crash_image(img));
                }
            }
        }
        Ok((Journal { part, s, main: None, spare, gen, found: Ghost(rs), sure: Ghost(all) }, recs))
    }

    /// Adds a record to the next batch. Nothing reaches the device.
    pub fn append(&mut self, rec: &[u8]) -> (r: Result<(), WalError>)
        requires
            exists|d: DiskState| #[trigger] old(self).inv(d) && !d.dead,
            old(self).settled(),
        ensures
            forall|d: DiskState| #[trigger] old(self).inv(d) ==> final(self).inv(d),
            final(self).same(*old(self)),
            final(self).room() == old(self).room(),
            final(self)@.synced == old(self)@.synced,
            r is Ok ==> final(self)@.buffered == old(self)@.buffered.push(rec@),
            r is Ok ==> chunks_len(encode(final(self)@.buffered).len()) <= old(self).room(),
            r is Err ==> final(self)@.buffered == old(self)@.buffered,
            r matches Err(e) ==> e is Full && !old(self).fits(rec@.len()),
    {
        let ghost j0 = *self;
        proof {
            let d = choose|d: DiskState| #[trigger] self.inv(d) && !d.dead;
            assert(self.main->Some_0.inv(d));
        }
        match &mut self.main {
            Some(w) => w.append(rec),
            None => Err(WalError::Full),
        }
    }

    /// What stays as it is while the log grows.
    pub open spec fn same(self, o: Journal) -> bool {
        &&& self.part() == o.part()
        &&& self.gen() == o.gen()
        &&& self.settled() == o.settled()
        &&& self.sure() == o.sure()
    }

    /// A record of `n` bytes can be appended.
    pub open spec fn fits(&self, n: nat) -> bool {
        &&& n <= u32::MAX
        &&& encode(self@.buffered).len() + 4 + n + DATA <= usize::MAX
        &&& chunks_len(encode(self@.buffered).len() + 4 + n) <= self.room()
    }

    pub fn free(&self) -> (r: u64)
        requires
            exists|d: DiskState| #[trigger] self.inv(d) && !d.dead,
        ensures
            r == self.room(),
    {
        proof {
            let d = choose|d: DiskState| #[trigger] self.inv(d) && !d.dead;
            if self.main is Some {
                assert(self.main->Some_0.inv(d));
            }
        }
        match &self.main {
            Some(w) => w.free(),
            None => 0,
        }
    }

    /// Bytes that wait for a `sync`.
    pub fn waiting(&self) -> (r: usize)
        requires
            exists|d: DiskState| #[trigger] self.inv(d) && !d.dead,
        ensures
            r == encode(self@.buffered).len(),
    {
        proof {
            let d = choose|d: DiskState| #[trigger] self.inv(d) && !d.dead;
            if self.main is Some {
                assert(self.main->Some_0.inv(d));
            }
        }
        match &self.main {
            Some(w) => w.waiting(),
            None => 0,
        }
    }

    /// Whether every record is durable.
    pub fn idle(&self) -> (r: bool)
        requires
            exists|d: DiskState| #[trigger] self.inv(d) && !d.dead,
        ensures
            r == (self@.buffered.len() == 0),
    {
        proof {
            let d = choose|d: DiskState| #[trigger] self.inv(d) && !d.dead;
            if self.main is Some {
                assert(self.main->Some_0.inv(d));
            }
        }
        match &self.main {
            Some(w) => w.idle(),
            None => true,
        }
    }

    /// Makes every buffered record durable, all at once.
    pub fn sync<D: Disk>(&mut self, dev: &mut D) -> (r: Result<(), IoError>)
        requires
            old(self).inv(old(dev)@),
            old(self).settled(),
            !old(dev)@.dead,
        ensures
            final(self).inv(final(dev)@),
            final(self).same(*old(self)),
            final(dev)@.dead == (r is Err),
            calls(old(dev)@, final(dev)@) <= chunks_len(encode(old(self)@.buffered).len()) + 4,
            r is Ok ==> final(self)@.synced == old(self)@.synced + old(self)@.buffered && final(self)@.buffered.len() == 0,
            r is Ok && old(self)@.buffered.len() > 0 ==> final(self).room() == old(self).room() - chunks_len(
                encode(old(self)@.buffered).len(),
            ),
            r is Err ==> old(dev)@.faulty,
            old(self).part().steps(
                old(dev)@,
                final(dev)@,
                |img: Image| journal_yields(img, old(self)@.synced, old(self)@.synced + old(self)@.buffered),
            ),
    {
        hide(pair_good);
        hide(pair_reads);
        let ghost d0 = dev@;
        let ghost (p, s) = (self.part, self.s);
        let ghost a = self@.synced;
        let ghost b = a + self@.buffered;
        let ghost g = self.gen;
        let ghost q = |img: Image| journal_yields(img, a, b);
        match &mut self.main {
            Some(w) => {
                proof {
                    w.lemma_next_gen(d0);
                    self.spare.lemma_quiet(d0);
                }
                let r = w.sync(dev);
                proof {
                    let t = |img: Image| wal_turns(img, a, b, g);
                    assert forall|img: Image| #[trigger] t(half(img, s)) && img.len() == p.n && sub(p, !s).on(d0).crash_image(
                        half(img, !s),
                    ) implies q(img) by {
                        lemma_sides(img, s);
                        lemma_pair_sync(half(img, s), half(img, !s), a, b, g);
                    }
                    lemma_half_steps(p, s, d0, dev@, t, q);
                    if !dev@.dead {
                        lemma_half_calm(p, s, d0, dev@, t);
                    }
                    self.spare.lemma_calm(d0, dev@);
                }
                r
            },
            None => Err(IoError),
        }
    }

    /// Replaces the log by one with the records `recs`, of the next generation, atomically.
    pub fn turn<D: Disk>(&mut self, dev: &mut D, recs: &Vec<Vec<u8>>) -> (r: Result<(), WalError>)
        requires
            old(self).inv(old(dev)@),
            !old(dev)@.dead,
            recs@.len() > 0,
            recs@[0]@.len() >= 4,
            gen_rec(recs@.map_values(|x: Vec<u8>| x@)) == next(old(self).gen()),
        ensures
            final(self).inv(final(dev)@),
            final(self).part() == old(self).part(),
            final(dev)@.dead == (r == Err::<(), WalError>(WalError::Io)),
            r is Err ==> final(self).same(*old(self)),
            r matches Err(e) ==> if e is Full {
                &&& *final(dev) == *old(dev)
                &&& final(self)@ == old(self)@
                &&& final(self).room() == old(self).room()
                &&& !old(self).takes(recs@.map_values(|x: Vec<u8>| x@))
            } else {
                e is Io && old(dev)@.faulty
            },
            r is Ok ==> {
                let rs = recs@.map_values(|x: Vec<u8>| x@);
                &&& final(self).settled()
                &&& final(self).gen() == next(old(self).gen())
                &&& final(self)@.synced == rs
                &&& final(self)@.buffered.len() == 0
                &&& final(self).room() == final(self).cap() - chunks_len(encode(rs).len())
            },
            calls(old(dev)@, final(dev)@) <= old(self).turn_calls(encode(recs@.map_values(|x: Vec<u8>| x@)).len()),
            old(self).part().steps(old(dev)@, final(dev)@, any()),
            old(self).sure() ==> old(self).part().steps(
                old(dev)@,
                final(dev)@,
                journal_turns(old(self).part().on(old(dev)@), recs@.map_values(|x: Vec<u8>| x@)),
            ),
    {
        hide(pair_good);
        hide(pair_reads);
        hide(journal_turns);
        let ghost d0 = dev@;
        let ghost j0 = *self;
        let ghost (p, s) = (self.part, self.s);
        let ghost m = p.on(d0);
        let ghost rs = recs@.map_values(|x: Vec<u8>| x@);
        let ghost g = self.gen;
        let ghost q = journal_turns(m, rs);
        proof {
            p.lemma_steps_refl(d0, any());
            p.lemma_steps_refl(d0, q);
            self.spare.lemma_quiet(d0);
            assert(self.spare@.synced =~= Seq::empty());
            assert(self.spare@.buffered =~= rs.take(0));
            self.spare.lemma_empty_room(d0);
        }
        let mut i: usize = 0;
        while i < recs.len()
            invariant
                i <= recs@.len(),
                recs@.len() > 0,
                rs == recs@.map_values(|x: Vec<u8>| x@),
                d0 == dev@,
                *dev == *old(dev),
                !d0.dead,
                j0 == *old(self),
                j0.inv(d0),
                self.spare.inv(d0),
                self.spare.part() == j0.spare.part(),
                self.part == j0.part,
                self.s == j0.s,
                self.main == j0.main,
                self.gen == j0.gen,
                self.found == j0.found,
                self.sure == j0.sure,
                self.spare.room() == j0.spare.room() == j0.cap(),
                self.spare@.synced == Seq::<Seq<u8>>::empty(),
                self.spare@.buffered == rs.take(i as int),
                i > 0 ==> chunks_len(encode(rs.take(i as int)).len()) <= self.spare.room(),
                p == j0.part,
                m == p.on(d0),
                q == journal_turns(m, rs),
                p.steps(d0, d0, any()),
                p.steps(d0, d0, q),
            decreases recs@.len() - i,
        {
            let ghost w0 = self.spare;
            let r = self.spare.append(recs[i].as_slice());
            if r.is_err() {
                proof {
                    if j0.takes(rs) {
                        lemma_encode_take(rs, i as int + 1);
                        assert(rs.take(i + 1).drop_last() =~= rs.take(i as int));
                        lemma_chunks_more(encode(rs.take(i + 1)).len(), encode(rs).len());
                        assert(rs.take(i + 1).last() == recs@[i as int]@);
                    }
                }
                self.spare.forget();
                return Err(WalError::Full);
            }
            assert(rs.take(i as int).push(recs@[i as int]@) =~= rs.take(i + 1));
            i += 1;
        }
        proof {
            assert(rs.take(i as int) =~= rs);
            self.spare.lemma_next_gen(d0);
            assert(self.spare.next_gen() == next(g));
        }
        let r = self.spare.sync(dev);
        let ghost d1 = dev@;
        proof {
            assert(Seq::<Seq<u8>>::empty() + rs =~= rs);
            let t = |img: Image| wal_turns(img, Seq::empty(), rs, next(g));
            lemma_half_steps(p, !s, d0, d1, t, any());
            if j0.sure() {
                j0.lemma_main(d0);
                lemma_turn_new(p, s, d0, d1, rs, g);
            }
            if !d1.dead {
                lemma_half_calm(p, !s, d0, d1, t);
            }
            if self.main is Some {
                self.main->Some_0.lemma_calm(d0, d1);
            }
        }
        if r.is_err() {
            return Err(WalError::Io);
        }
        let h = Part { lo: if self.s { self.part.lo + self.part.n / 2 } else { self.part.lo }, n: self.part.n / 2 };
        assert(h == sub(p, s));
        proof {
            self.spare.lemma_quiet(d1);
        }
        let r = Wal::create(h, dev);
        let ghost d2 = dev@;
        proof {
            lemma_half_steps(p, s, d1, d2, any(), any());
            p.lemma_steps_trans(d0, d1, d2, any());
            if j0.sure() {
                h.lemma_calm_image(d0, d1);
                lemma_turn_old(p, s, d1, d2, m, rs, g);
                p.lemma_steps_trans(d0, d1, d2, q);
            }
            if !d2.dead {
                lemma_half_calm(p, s, d1, d2, any());
            }
            self.spare.lemma_calm(d1, d2);
            if self.main is Some && d2.dead {
                self.main->Some_0.lemma_dead(d1, d2);
            }
        }
        let mut w = match r {
            Ok(w) => w,
            Err(_) => return Err(WalError::Io),
        };
        core::mem::swap(&mut self.spare, &mut w);
        self.main = Some(w);
        self.s = !self.s;
        self.gen = next_exec(self.gen);
        self.sure = Ghost(true);
        Ok(())
    }

    /// `turn` can be given `rs`.
    pub open spec fn takes(&self, rs: Records) -> bool {
        &&& chunks_len(encode(rs).len()) <= self.cap()
        &&& encode(rs).len() + DATA <= usize::MAX
        &&& forall|i: int| 0 <= i < rs.len() ==> (#[trigger] rs[i]).len() <= u32::MAX
    }

    /// The most calls `turn` makes for `n` bytes of records.
    pub open spec fn turn_calls(&self, n: nat) -> int {
        chunks_len(n) + (self.part().n / 2) / 1361 + 8
    }
}

/// The half with the log that counts, if there is one, from the pages in each.
fn choose_half(a: &Vec<Vec<u8>>, b: &Vec<Vec<u8>>) -> (r: Option<bool>)
    ensures
        ({
            let (pa, pb) = (a@.map_values(|x: Vec<u8>| x@), b@.map_values(|x: Vec<u8>| x@));
            match r {
                Some(false) => pa.len() > 0 && (pb.len() == 0 || gen_of(pa[0]) == next(gen_of(pb[0]))),
                Some(true) => pb.len() > 0 && (pa.len() == 0 || gen_of(pb[0]) == next(gen_of(pa[0]))),
                None => (pa.len() == 0) == (pb.len() == 0) && (pa.len() > 0 ==> gen_of(pa[0]) != next(gen_of(pb[0])) && gen_of(pb[0])
                    != next(gen_of(pa[0]))),
            }
        }),
{
    if b.len() == 0 {
        if a.len() == 0 {
            None
        } else {
            Some(false)
        }
    } else if a.len() == 0 {
        Some(true)
    } else {
        let (g, h) = (first_gen(a), first_gen(b));
        if g == next_exec(h) {
            Some(false)
        } else if h == next_exec(g) {
            Some(true)
        } else {
            None
        }
    }
}

fn first_gen(a: &Vec<Vec<u8>>) -> (g: u32)
    requires
        a@.len() > 0,
    ensures
        g == gen_of(a@.map_values(|x: Vec<u8>| x@)[0]),
{
    gen_exec(a[0].as_slice())
}

// --- the proofs about `open` ---

/// Images of the halves make a good pair.
proof fn lemma_half_pairs(p: Part, d: DiskState, s: bool, x: Image, y: Image)
    requires
        even(p),
        p.ready(d),
        journal_sure(p.on(d)),
        sub(p, s).on(d).crash_image(x),
        sub(p, !s).on(d).crash_image(y),
    ensures
        pair_good(x, y),
{
    let img = lemma_joint(p, d.media, s, x, y);
    lemma_sides(img, s);
}

/// And what the pair is read as, the journal could be read as.
proof fn lemma_half_reads(p: Part, d: DiskState, s: bool, x: Image, y: Image)
    requires
        even(p),
        p.ready(d),
        sub(p, s).on(d).crash_image(x),
        sub(p, !s).on(d).crash_image(y),
    ensures
        forall|rs: Records| #[trigger] pair_reads(x, y, rs) ==> journal_could(p.on(d), rs),
{
    let img = lemma_joint(p, d.media, s, x, y);
    lemma_sides(img, s);
    assert forall|rs: Records| #[trigger] pair_reads(x, y, rs) implies journal_could(p.on(d), rs) by {
        assert(journal_reads(img, rs));
    }
}

/// If recovery of the journal is sure, so is that of each half.
proof fn lemma_half_sure(p: Part, d: DiskState)
    requires
        even(p),
        p.ready(d),
    ensures
        journal_sure(p.on(d)) ==> forall|s: bool| #[trigger] sure(sub(p, s).on(d)),
{
    if journal_sure(p.on(d)) {
        assert forall|s: bool| #[trigger] sure(sub(p, s).on(d)) by {
            sub(p, !s).lemma_wf(d);
            lemma_cur_image(sub(p, !s).on(d));
            assert forall|x: Image| #[trigger] sub(p, s).on(d).crash_image(x) implies good(x) by {
                lemma_half_pairs(p, d, s, x, sub(p, !s).on(d).cur);
            }
        }
    }
}

proof fn lemma_open_pin(p: Part, s: bool, a: DiskState, b: DiskState, u: Image)
    requires
        even(p),
        p.ready(a),
        journal_sure(p.on(a)),
        sub(p, s).on(a).crash_image(u),
        starts(u),
        sub(p, s).steps(a, b, pins(sub(p, s).on(a))),
    ensures
        p.steps(a, b, journal_reopens(p.on(a))),
{
    hide(pair_good);
    hide(pair_reads);
    let mx = sub(p, s).on(a);
    let r = journal_reopens(p.on(a));
    assert forall|img: Image| #[trigger] pins(mx)(half(img, s)) && img.len() == p.n && sub(p, !s).on(a).crash_image(half(img, !s)) implies r(
        img,
    ) by {
        let (x1, y) = (half(img, s), half(img, !s));
        let x = choose|x: Image| #[trigger] mx.crash_image(x) && fades(x, x1);
        let w = if empties(x1) {
            choose|w: Image| #[trigger] mx.crash_image(w) && empties(w)
        } else {
            x
        };
        lemma_half_pairs(p, a, s, x, y);
        lemma_half_pairs(p, a, s, w, y);
        lemma_half_reads(p, a, s, x, y);
        lemma_half_reads(p, a, s, w, y);
        lemma_pair_pin(x, y, x1, w);
        lemma_sides(img, s);
    }
    lemma_half_steps(p, s, a, b, pins(mx), r);
}

/// Every reading of the log that counts is of its generation, and beats `v`.
proof fn lemma_open_beats(p: Part, s: bool, a: DiskState, u: Image, v: Image, x: Image)
    requires
        even(p),
        p.ready(a),
        journal_sure(p.on(a)),
        sub(p, s).on(a).crash_image(u),
        sub(p, !s).on(a).crash_image(v),
        sub(p, s).on(a).crash_image(x),
        beats(u, v),
        starts(x),
    ensures
        beats(x, v),
        gen_in(x) == gen_in(u),
{
    lemma_half_sure(p, a);
    sub(p, s).lemma_wf(a);
    assert(sure(sub(p, s).on(a)));
    lemma_one_gen(sub(p, s).on(a), x, u);
}

/// What can be left of the log that counts once it is pinned.
proof fn lemma_open_pinned(p: Part, s: bool, a: DiskState, b: DiskState, u: Image, x1: Image) -> (x: Image)
    requires
        even(p),
        p.ready(a),
        sub(p, s).steps(a, b, pins(sub(p, s).on(a))),
        b.trace.len() > a.trace.len(),
        sub(p, s).on(b).crash_image(x1),
    ensures
        sub(p, s).on(a).crash_image(x),
        fades(x, x1),
{
    let mx = sub(p, s).on(a);
    assert(sub(p, s).of(b.trace.last()).crash_image(x1));
    assert(pins(mx)(x1));
    choose|x: Image| #[trigger] mx.crash_image(x) && fades(x, x1)
}

proof fn lemma_open_wipe_one(p: Part, s: bool, a: DiskState, b: DiskState, u: Image, v: Image, img: Image)
    requires
        even(p),
        p.ready(a),
        p.ready(b),
        journal_sure(p.on(a)),
        sub(p, s).on(a).crash_image(u),
        sub(p, !s).on(a).crash_image(v),
        beats(u, v),
        sub(p, s).steps(a, b, pins(sub(p, s).on(a))),
        b.trace.len() > a.trace.len(),
        forall|x: Image| #[trigger] sub(p, s).on(b).crash_image(x) ==> on_at(x, 0),
        sub(p, !s).calm(a, b),
        wanes(sub(p, !s).on(b))(half(img, !s)),
        sub(p, s).on(b).crash_image(half(img, s)),
    ensures
        journal_reopens(p.on(a))(img),
{
    hide(pair_good);
    hide(pair_reads);
    hide(good);
    hide(even);
    hide(Part::steps);
    let my = sub(p, !s).on(b);
    assert(sub(p, !s).ready(a)) by {
        reveal(even);
    }
    sub(p, !s).lemma_calm_image(a, b);
    let (x1, y1) = (half(img, s), half(img, !s));
    let y = choose|y: Image| #[trigger] my.crash_image(y) && fades(y, y1);
    let x = lemma_open_pinned(p, s, a, b, u, x1);
    if starts(x) {
        lemma_open_beats(p, s, a, u, v, x);
    }
    lemma_half_pairs(p, a, s, x, y);
    lemma_half_pairs(p, a, s, x, v);
    lemma_half_reads(p, a, s, x, y);
    lemma_half_reads(p, a, s, x, v);
    lemma_pair_wipe(x, y, v, x1, y1);
    lemma_sides(img, s);
}

proof fn lemma_open_wipe(p: Part, s: bool, a: DiskState, b: DiskState, c: DiskState, u: Image, v: Image)
    requires
        even(p),
        p.ready(a),
        p.ready(b),
        journal_sure(p.on(a)),
        sub(p, s).on(a).crash_image(u),
        sub(p, !s).on(a).crash_image(v),
        beats(u, v),
        sub(p, s).steps(a, b, pins(sub(p, s).on(a))),
        b.trace.len() > a.trace.len(),
        forall|x: Image| #[trigger] sub(p, s).on(b).crash_image(x) ==> on_at(x, 0),
        sub(p, !s).calm(a, b),
        sub(p, !s).steps(b, c, any()),
        sure(sub(p, !s).on(b)) ==> sub(p, !s).steps(b, c, wanes(sub(p, !s).on(b))),
    ensures
        p.steps(b, c, journal_reopens(p.on(a))),
{
    hide(pair_good);
    hide(pair_reads);
    let my = sub(p, !s).on(b);
    let r = journal_reopens(p.on(a));
    sub(p, !s).lemma_calm_image(a, b);
    lemma_half_sure(p, a);
    assert(sure(sub(p, !s).on(a)));
    assert(sure(my));
    let n = !s;
    assert(!n == s);
    assert forall|img: Image| #[trigger] wanes(my)(half(img, n)) && img.len() == p.n && sub(p, s).on(b).crash_image(half(img, s)) implies r(
        img,
    ) by {
        lemma_open_wipe_one(p, s, a, b, u, v, img);
    }
    lemma_half_steps(p, n, b, c, wanes(my), r);
}

proof fn lemma_open_firm(p: Part, s: bool, a: DiskState, b: DiskState, u: Image, v: Image)
    requires
        even(p),
        p.ready(a),
        journal_sure(p.on(a)),
        sub(p, s).on(a).crash_image(u),
        sub(p, !s).on(a).crash_image(v),
        beats(u, v),
        sub(p, s).steps(a, b, pins(sub(p, s).on(a))),
        b.trace.len() > a.trace.len(),
        forall|x: Image| #[trigger] sub(p, s).on(b).crash_image(x) ==> on_at(x, 0),
    ensures
        firm_log(sub(p, s).on(b), gen_in(u)),
{
    assert forall|x1: Image| #[trigger] sub(p, s).on(b).crash_image(x1) implies good(x1) && full(x1) && on_at(x1, 0) && gen_in(x1) == gen_in(
        u,
    ) by {
        let x = lemma_open_pinned(p, s, a, b, u, x1);
        assert(on_at(x1, 0));
        assert(starts(x1));
        lemma_open_beats(p, s, a, u, v, x);
        lemma_half_pairs(p, a, s, x, v);
    }
}

// --- the proofs about `turn` ---

proof fn lemma_turn_new_one(p: Part, s: bool, a: DiskState, rs: Records, g: u32, img: Image)
    requires
        even(p),
        p.ready(a),
        firm_log(sub(p, s).on(a), g),
        forall|y: Image| #[trigger] other(p, s).on(a).crash_image(y) ==> good(y) && off_at(y, 0),
        wal_turns(half(img, !s), Seq::empty(), rs, next(g)),
        sub(p, s).on(a).crash_image(half(img, s)),
    ensures
        journal_turns(p.on(a), rs)(img),
{
    hide(pair_good);
    hide(pair_reads);
    hide(good);
    hide(full);
    hide(gives);
    let o = other(p, s);
    o.lemma_wf(a);
    lemma_cur_image(o.on(a));
    let (x, y, y0) = (half(img, s), half(img, !s), o.on(a).cur);
    lemma_pair_new(x, y, rs, g);
    lemma_pair_alone(x, y0);
    lemma_half_reads(p, a, s, x, y0);
    lemma_sides(img, s);
    assert forall|q: Records| #[trigger] journal_reads(img, q) implies q == rs || journal_could(p.on(a), q) by {
        assert(pair_reads(x, y, q));
        if gives(x, q) {
            assert(pair_reads(x, y0, q));
        }
    }
}

proof fn lemma_turn_new(p: Part, s: bool, a: DiskState, b: DiskState, rs: Records, g: u32)
    requires
        even(p),
        p.ready(a),
        firm_log(sub(p, s).on(a), g),
        forall|y: Image| #[trigger] other(p, s).on(a).crash_image(y) ==> good(y) && off_at(y, 0),
        sub(p, !s).steps(a, b, |img: Image| wal_turns(img, Seq::empty(), rs, next(g))),
    ensures
        p.steps(a, b, journal_turns(p.on(a), rs)),
{
    hide(pair_good);
    hide(pair_reads);
    hide(journal_turns);
    hide(good);
    hide(full);
    let t = |img: Image| wal_turns(img, Seq::empty(), rs, next(g));
    let r = journal_turns(p.on(a), rs);
    let n = !s;
    assert(!n == s);
    assert forall|img: Image| #[trigger] t(half(img, n)) && img.len() == p.n && sub(p, s).on(a).crash_image(half(img, s)) implies r(img) by {
        lemma_turn_new_one(p, s, a, rs, g, img);
    }
    lemma_half_steps(p, n, a, b, t, r);
}

proof fn lemma_turn_old_one(mx: Media, s: bool, m: Media, rs: Records, g: u32, img: Image)
    requires
        firm_log(mx, g),
        wanes(mx)(half(img, s)),
        wal_yields(half(img, !s), rs, rs),
        full(half(img, !s)),
        on_at(half(img, !s), 0),
        gen_in(half(img, !s)) == next(g),
    ensures
        journal_turns(m, rs)(img),
{
    hide(pair_good);
    hide(pair_reads);
    hide(full);
    hide(holds);
    let (x1, y) = (half(img, s), half(img, !s));
    let x = choose|x: Image| #[trigger] mx.crash_image(x) && fades(x, x1);
    lemma_pair_old(x1, y, rs, g);
    lemma_sides(img, s);
}

proof fn lemma_turn_old(p: Part, s: bool, a: DiskState, b: DiskState, m: Media, rs: Records, g: u32)
    requires
        even(p),
        p.ready(a),
        firm_log(sub(p, s).on(a), g),
        forall|y: Image| #[trigger]
            other(p, s).on(a).crash_image(y) ==> wal_yields(y, rs, rs) && full(y) && on_at(y, 0) && gen_in(y) == next(g),
        sure(sub(p, s).on(a)) ==> sub(p, s).steps(a, b, wanes(sub(p, s).on(a))),
    ensures
        p.steps(a, b, journal_turns(m, rs)),
{
    hide(pair_good);
    hide(pair_reads);
    hide(journal_turns);
    hide(good);
    hide(full);
    let mx = sub(p, s).on(a);
    let r = journal_turns(m, rs);
    assert(sure(mx));
    assert forall|img: Image| #[trigger] wanes(mx)(half(img, s)) && img.len() == p.n && sub(p, !s).on(a).crash_image(half(img, !s)) implies r(
        img,
    ) by {
        assert(other(p, s).on(a).crash_image(half(img, !s)));
        lemma_turn_old_one(mx, s, m, rs, g, img);
    }
    lemma_half_steps(p, s, a, b, wanes(mx), r);
}

/// Fewer records take no more bytes.
pub proof fn lemma_encode_take(rs: Records, k: int)
    requires
        0 <= k <= rs.len(),
    ensures
        encode(rs.take(k)).len() <= encode(rs).len(),
        k > 0 ==> encode(rs.take(k)).len() == encode(rs.take(k - 1)).len() + 4 + rs[k - 1].len(),
{
    assert(rs.take(k) + rs.skip(k) =~= rs);
    lemma_encode_add(rs.take(k), rs.skip(k));
    if k > 0 {
        assert(rs.take(k).drop_last() =~= rs.take(k - 1));
    }
}

} // verus!
