//! One log or the other: `Journal`, which flushes twice a commit, or `Ring`, which flushes once and does not always notice if the device loses a write of the log. Both have the same calls;
//! here each is said once, of a log of a kind (`Flushes`). What only one of them promises is said of that kind.
use crate::disk::*;
use crate::journal::*;
use crate::lane::*;
use crate::log::DATA;
#[cfg(verus_only)]
use crate::log::{blocks_of, chunks_len};
use crate::part::*;
use crate::ring::*;
use crate::wal::*;
use vstd::prelude::*;

verus! {

/// How often a log flushes to make a commit durable. A log is made with one of them, for ever.
#[derive(Structural, Clone, Copy, PartialEq, Eq, Debug)]
pub enum Flushes {
    /// `Journal`.
    Two,
    /// `Ring`.
    One,
}

impl Flushes {
    /// Bytes of records in a block.
    pub open spec fn load(self) -> nat {
        match self {
            Flushes::Two => DATA as nat,
            Flushes::One => LOAD as nat,
        }
    }

    pub fn load_exec(self) -> (n: usize)
        ensures
            n == self.load(),
            n == 4076 || n == 3509,
    {
        match self {
            Flushes::Two => DATA,
            Flushes::One => LOAD,
        }
    }

    /// Blocks that `n` bytes of records fill, one at least.
    pub open spec fn blocks(self, n: nat) -> nat {
        match self {
            Flushes::Two => chunks_len(n),
            Flushes::One => blocks_for(n),
        }
    }

    /// Calls of a sync beside those that write the blocks of the records.
    pub open spec fn ends(self) -> nat {
        match self {
            Flushes::Two => 4,
            Flushes::One => 1,
        }
    }

    /// The most calls of an open of a log on a part of `n` blocks.
    pub open spec fn opening(self, n: nat) -> nat {
        match self {
            Flushes::Two => 5,
            Flushes::One => n + 3,
        }
    }

    /// The number that says so on a device.
    pub open spec fn byte(self) -> u8 {
        match self {
            Flushes::Two => 0,
            Flushes::One => 1,
        }
    }

    pub fn byte_exec(self) -> (b: u8)
        ensures
            b == self.byte(),
    {
        match self {
            Flushes::Two => 0,
            Flushes::One => 1,
        }
    }

    pub fn of(b: u8) -> (r: Option<Flushes>)
        ensures
            r matches Some(k) ==> k.byte() == b,
            r is None ==> b > 1,
    {
        match b {
            0 => Some(Flushes::Two),
            1 => Some(Flushes::One),
            _ => None,
        }
    }
}

/// How many blocks some bytes fill, without a case for each kind.
pub proof fn lemma_blocks(k: Flushes, n: nat)
    ensures
        k.blocks(n) == if n == 0 {
            1
        } else {
            (n + k.load() - 1) / k.load() as int
        },
{
}

/// More bytes fill no fewer.
pub proof fn lemma_blocks_more(k: Flushes, a: nat, b: nat)
    requires
        a <= b,
    ensures
        1 <= k.blocks(a) <= k.blocks(b),
{
}

/// So many fit in `c` blocks.
pub proof fn lemma_blocks_fit(k: Flushes, n: nat, c: int)
    requires
        1 <= c,
        n <= k.load() * c,
    ensures
        k.blocks(n) <= c,
{
    let l = k.load() as int;
    if n > 0 {
        assert((n + l - 1) / l <= c) by (nonlinear_arith)
            requires
                0 < l,
                n <= l * c,
        ;
    }
}

/// Recovery of `img` as a log of this kind succeeds.
pub open spec fn either_good(k: Flushes, img: Image) -> bool {
    match k {
        Flushes::Two => journal_good(img),
        Flushes::One => ring_good(img),
    }
}

/// It may yield `rs`.
pub open spec fn either_reads(k: Flushes, img: Image, rs: Records) -> bool {
    match k {
        Flushes::Two => journal_reads(img, rs),
        Flushes::One => ring_reads(img, rs),
    }
}

/// Recovery succeeds and yields `a` or `b`.
pub open spec fn either_yields(k: Flushes, img: Image, a: Records, b: Records) -> bool {
    &&& either_good(k, img)
    &&& forall|rs: Records| #[trigger] either_reads(k, img, rs) ==> rs == a || rs == b
}

/// Whatever a crash at `m` leaves, recovery succeeds.
pub open spec fn either_sure(k: Flushes, m: Media) -> bool {
    forall|img: Image| #[trigger] m.crash_image(img) ==> either_good(k, img)
}

/// After a crash at `m` recovery may yield `rs`.
pub open spec fn either_could(k: Flushes, m: Media, rs: Records) -> bool {
    exists|base: Image| #[trigger] m.crash_image(base) && either_reads(k, base, rs)
}

/// Recovery succeeds and yields `new`, or what it could after a crash at `m`.
pub open spec fn either_turns(k: Flushes, m: Media, new: Records) -> spec_fn(Image) -> bool {
    |img: Image| either_good(k, img) && forall|rs: Records| #[trigger] either_reads(k, img, rs) ==> rs == new || either_could(k, m, rs)
}

/// Recovery succeeds and yields what it could after a crash at `m`.
pub open spec fn either_reopens(k: Flushes, m: Media) -> spec_fn(Image) -> bool {
    |img: Image| either_good(k, img) && forall|rs: Records| #[trigger] either_reads(k, img, rs) ==> either_could(k, m, rs)
}

/// These are the journal's and the ring's own.
proof fn lemma_kinds(m: Media)
    ensures
        either_sure(Flushes::Two, m) == journal_sure(m),
        either_sure(Flushes::One, m) == ring_sure(m),
        forall|rs: Records| #[trigger] either_could(Flushes::Two, m, rs) == journal_could(m, rs),
        forall|rs: Records| #[trigger] either_could(Flushes::One, m, rs) == ring_could(m, rs),
        forall|img: Image| #[trigger] either_reopens(Flushes::Two, m)(img) == journal_reopens(m)(img),
        forall|img: Image| #[trigger] either_reopens(Flushes::One, m)(img) == ring_reopens(m)(img),
        forall|rs: Records, img: Image| #[trigger] either_turns(Flushes::Two, m, rs)(img) == journal_turns(m, rs)(img),
        forall|rs: Records, img: Image| #[trigger] either_turns(Flushes::One, m, rs)(img) == ring_turns(m, rs)(img),
{
    hide(journal_good);
    hide(journal_reads);
    hide(ring_good);
    hide(ring_reads);
    let (t, o) = (Flushes::Two, Flushes::One);
    if either_sure(t, m) {
        assert forall|img: Image| #[trigger] m.crash_image(img) implies journal_good(img) by {
            assert(either_good(t, img));
        }
    }
    if either_sure(o, m) {
        assert forall|img: Image| #[trigger] m.crash_image(img) implies ring_good(img) by {
            assert(either_good(o, img));
        }
    }
    assert forall|rs: Records| #[trigger] either_could(t, m, rs) == journal_could(m, rs) by {
        if either_could(t, m, rs) {
            let b = choose|b: Image| #[trigger] m.crash_image(b) && either_reads(t, b, rs);
            assert(journal_reads(b, rs));
        }
        if journal_could(m, rs) {
            let b = choose|b: Image| #[trigger] m.crash_image(b) && journal_reads(b, rs);
            assert(either_reads(t, b, rs));
        }
    }
    assert forall|rs: Records| #[trigger] either_could(o, m, rs) == ring_could(m, rs) by {
        if either_could(o, m, rs) {
            let b = choose|b: Image| #[trigger] m.crash_image(b) && either_reads(o, b, rs);
            assert(ring_reads(b, rs));
        }
        if ring_could(m, rs) {
            let b = choose|b: Image| #[trigger] m.crash_image(b) && ring_reads(b, rs);
            assert(either_reads(o, b, rs));
        }
    }
    assert forall|img: Image, rs: Records| #[trigger] either_reads(t, img, rs) == journal_reads(img, rs) by {}
    assert forall|img: Image, rs: Records| #[trigger] either_reads(o, img, rs) == ring_reads(img, rs) by {}
    lemma_kinds_of(m);
}

proof fn lemma_kinds_of(m: Media)
    requires
        forall|rs: Records| #[trigger] either_could(Flushes::Two, m, rs) == journal_could(m, rs),
        forall|rs: Records| #[trigger] either_could(Flushes::One, m, rs) == ring_could(m, rs),
    ensures
        forall|img: Image| #[trigger] either_reopens(Flushes::Two, m)(img) == journal_reopens(m)(img),
        forall|img: Image| #[trigger] either_reopens(Flushes::One, m)(img) == ring_reopens(m)(img),
        forall|rs: Records, img: Image| #[trigger] either_turns(Flushes::Two, m, rs)(img) == journal_turns(m, rs)(img),
        forall|rs: Records, img: Image| #[trigger] either_turns(Flushes::One, m, rs)(img) == ring_turns(m, rs)(img),
{
    hide(journal_good);
    hide(journal_reads);
    hide(ring_good);
    hide(ring_reads);
    hide(either_could);
    hide(journal_could);
    hide(ring_could);
    let (t, o) = (Flushes::Two, Flushes::One);
    assert forall|img: Image| #[trigger] either_reopens(t, m)(img) == journal_reopens(m)(img) by {
        assert(forall|rs: Records| #[trigger] either_reads(t, img, rs) == journal_reads(img, rs));
        assert(forall|rs: Records| #[trigger] journal_reads(img, rs) == either_reads(t, img, rs));
    }
    assert forall|img: Image| #[trigger] either_reopens(o, m)(img) == ring_reopens(m)(img) by {
        assert(forall|rs: Records| #[trigger] either_reads(o, img, rs) == ring_reads(img, rs));
        assert(forall|rs: Records| #[trigger] ring_reads(img, rs) == either_reads(o, img, rs));
    }
    assert forall|new: Records, img: Image| #[trigger] either_turns(t, m, new)(img) == journal_turns(m, new)(img) by {
        assert(forall|rs: Records| #[trigger] either_reads(t, img, rs) == journal_reads(img, rs));
        assert(forall|rs: Records| #[trigger] journal_reads(img, rs) == either_reads(t, img, rs));
    }
    assert forall|new: Records, img: Image| #[trigger] either_turns(o, m, new)(img) == ring_turns(m, new)(img) by {
        assert(forall|rs: Records| #[trigger] either_reads(o, img, rs) == ring_reads(img, rs));
        assert(forall|rs: Records| #[trigger] ring_reads(img, rs) == either_reads(o, img, rs));
    }
}

proof fn lemma_kind_yields(k: Flushes, img: Image, a: Records, b: Records)
    ensures
        either_yields(k, img, a, b) == match k {
            Flushes::Two => journal_yields(img, a, b),
            Flushes::One => ring_yields(img, a, b),
        },
{
    hide(journal_good);
    hide(journal_reads);
    hide(ring_good);
    hide(ring_reads);
    assert(forall|rs: Records| k is Two ==> #[trigger] either_reads(k, img, rs) == journal_reads(img, rs));
    assert(forall|rs: Records| k is Two ==> #[trigger] journal_reads(img, rs) == either_reads(k, img, rs));
    assert(forall|rs: Records| k is One ==> #[trigger] either_reads(k, img, rs) == ring_reads(img, rs));
    assert(forall|rs: Records| k is One ==> #[trigger] ring_reads(img, rs) == either_reads(k, img, rs));
}

/// If recovery succeeds it yields something.
pub proof fn lemma_either_reads(k: Flushes, img: Image) -> (rs: Records)
    requires
        8 <= img.len() <= u32::MAX,
        either_good(k, img),
    ensures
        either_reads(k, img, rs),
        rs.len() > 0,
{
    match k {
        Flushes::Two => lemma_journal_reads(img),
        Flushes::One => lemma_ring_reads(img),
    }
}

/// A part that can hold either.
pub open spec fn holds_log(p: Part) -> bool {
    8 <= p.n <= u32::MAX && p.n % 2 == 0 && p.lo + p.n <= u64::MAX
}

pub enum Either {
    Two(Journal),
    One(Ring),
}

impl Either {
    pub open spec fn flushes(&self) -> Flushes {
        match self {
            Either::Two(_) => Flushes::Two,
            Either::One(_) => Flushes::One,
        }
    }

    pub open spec fn inv(&self, d: DiskState) -> bool {
        &&& holds_log(self.part())
        &&& match self {
            Either::Two(j) => j.inv(d),
            Either::One(j) => j.inv(d),
        }
    }

    pub open spec fn part(&self) -> Part {
        match self {
            Either::Two(j) => j.part(),
            Either::One(j) => j.part(),
        }
    }

    /// The log can grow: after a `turn`. A log of one flush can when it is opened, too.
    pub open spec fn settled(&self) -> bool {
        match self {
            Either::Two(j) => j.settled(),
            Either::One(j) => j.settled(),
        }
    }

    /// What a crash leaves is known: after `open`, if recovery was sure to succeed; once `settled`, always.
    pub open spec fn sure(&self) -> bool {
        match self {
            Either::Two(j) => j.sure(),
            Either::One(j) => j.sure(),
        }
    }

    pub open spec fn gen(&self) -> u32 {
        match self {
            Either::Two(j) => j.gen(),
            Either::One(j) => j.gen(),
        }
    }

    /// The records, the root first.
    pub open spec fn view(&self) -> WalView {
        match self {
            Either::Two(j) => j@,
            Either::One(j) => j@,
        }
    }

    /// Blocks not yet used by synced records.
    pub open spec fn room(&self) -> int {
        match self {
            Either::Two(j) => j.room(),
            Either::One(j) => j.room(),
        }
    }

    /// Blocks each log has for records, of `load` bytes.
    pub open spec fn cap(&self) -> int {
        blocks_of((self.part().n / 2) as int) - 1
    }

    pub open spec fn same(self, o: Either) -> bool {
        &&& self.flushes() == o.flushes()
        &&& self.part() == o.part()
        &&& self.gen() == o.gen()
        &&& self.settled() == o.settled()
        &&& self.sure() == o.sure()
    }

    /// A record of `n` bytes can be appended.
    pub open spec fn fits(&self, n: nat) -> bool {
        let k = self.flushes();
        &&& n <= u32::MAX
        &&& encode(self@.buffered).len() + 4 + n + k.load() <= usize::MAX
        &&& k.blocks(encode(self@.buffered).len() + 4 + n) <= self.room()
    }

    /// A log can have these records.
    pub open spec fn takes(&self, rs: Records) -> bool {
        let k = self.flushes();
        &&& k.blocks(encode(rs).len()) <= self.cap()
        &&& encode(rs).len() + k.load() <= usize::MAX
        &&& forall|i: int| 0 <= i < rs.len() ==> (#[trigger] rs[i]).len() <= u32::MAX
    }

    /// The most calls `turn` makes for `n` bytes of records.
    pub open spec fn turn_calls(&self, n: nat) -> int {
        self.flushes().blocks(n) + (self.part().n / 2) / 1361 + 8
    }

    pub fn flushes_exec(&self) -> (k: Flushes)
        ensures
            k == self.flushes(),
    {
        match self {
            Either::Two(_) => Flushes::Two,
            Either::One(_) => Flushes::One,
        }
    }

    pub fn part_exec(&self) -> (r: Part)
        ensures
            r == self.part(),
    {
        match self {
            Either::Two(j) => j.part_exec(),
            Either::One(j) => j.part_exec(),
        }
    }

    pub fn gen_exec(&self) -> (g: u32)
        ensures
            g == self.gen(),
    {
        match self {
            Either::Two(j) => j.gen_exec(),
            Either::One(j) => j.gen_exec(),
        }
    }

    pub proof fn lemma_part(&self, d: DiskState)
        requires
            self.inv(d),
        ensures
            holds_log(self.part()),
            self.settled() ==> self.sure(),
            !d.dead ==> self.part().ready(d),
            !d.dead && self.settled() ==> self@.synced.len() > 0,
            !d.dead && self.settled() ==> self.room() <= self.cap(),
    {
        match self {
            Either::Two(j) => j.lemma_part(d),
            Either::One(j) => j.lemma_part(d),
        }
    }

    /// The records fit in a log.
    pub proof fn lemma_size(&self, d: DiskState)
        requires
            self.inv(d),
            !d.dead,
            self.settled(),
        ensures
            encode(self@.synced + self@.buffered).len() == encode(self@.synced).len() + encode(self@.buffered).len(),
            encode(self@.synced + self@.buffered).len() <= self.flushes().load() * self.cap(),
    {
        match self {
            Either::Two(j) => j.lemma_size(d),
            Either::One(j) => j.lemma_size(d),
        }
    }

    /// Steps elsewhere on the device change nothing here.
    pub proof fn lemma_calm(&self, a: DiskState, b: DiskState)
        requires
            self.inv(a),
            !a.dead,
            b.dead || self.part().calm(a, b),
        ensures
            self.inv(b),
    {
        match self {
            Either::Two(j) => j.lemma_calm(a, b),
            Either::One(j) => j.lemma_calm(a, b),
        }
    }

    /// Between two calls a crash loses the buffered records and nothing else.
    pub proof fn lemma_quiet(&self, d: DiskState)
        requires
            self.inv(d),
            !d.dead,
            self.sure(),
        ensures
            self.part().ready(d),
            either_sure(self.flushes(), self.part().on(d)),
            self.settled() ==> forall|img: Image| #[trigger]
                self.part().on(d).crash_image(img) ==> either_yields(self.flushes(), img, self@.synced, self@.synced),
    {
        hide(journal_good);
        hide(journal_reads);
        hide(ring_good);
        hide(ring_reads);
        let m = self.part().on(d);
        let a = self@.synced;
        lemma_kinds(m);
        match self {
            Either::Two(j) => j.lemma_quiet(d),
            Either::One(j) => j.lemma_quiet(d),
        }
        if self.settled() {
            assert forall|img: Image| #[trigger] m.crash_image(img) implies either_yields(self.flushes(), img, a, a) by {
                lemma_kind_yields(self.flushes(), img, a, a);
            }
        }
    }

    /// `Journal::hinge`. A log of one flush has none.
    pub open spec fn hinge(&self) -> int {
        match self {
            Either::Two(j) => j.hinge(),
            Either::One(_) => 0,
        }
    }

    /// `Journal::unflagged`.
    pub open spec fn unflagged(&self, x: Seq<u8>) -> bool {
        self matches Either::Two(j) && j.unflagged(x)
    }

    /// `Journal::lemma_lost`. **Only of a log of two flushes**: one of one flush ends before a write that was lost, and nobody knows.
    pub proof fn lemma_lost(&self, d: DiskState, img: Image, x: Seq<u8>)
        requires
            self.flushes() is Two,
            self.inv(d),
            !d.dead,
            self.settled(),
            self.part().on(d).crash_image(img),
            self.unflagged(x),
        ensures
            0 <= self.hinge() < self.part().n,
            either_yields(Flushes::Two, img.update(self.hinge(), x), self@.synced, self@.synced),
    {
        if let Either::Two(j) = self {
            j.lemma_lost(d, img, x);
            lemma_kind_yields(Flushes::Two, img.update(j.hinge(), x), j@.synced, j@.synced);
        }
    }

    /// Makes the part such that a log can be put there. There is none before the first `turn`.
    pub fn create<D: Disk>(part: Part, dev: &mut D, k: Flushes) -> (r: Result<Either, IoError>)
        requires
            part.ready(old(dev)@),
            holds_log(part),
        ensures
            part.steps(old(dev)@, final(dev)@, any()),
            final(dev)@.dead == (r is Err),
            r matches Ok(j) ==> j.inv(final(dev)@) && j.part() == part && j.flushes() == k && !j.settled() && !j.sure() && j.gen() == 0,
            r is Err ==> old(dev)@.faulty,
    {
        match k {
            Flushes::Two => Ok(Either::Two(Journal::create(part, dev)?)),
            Flushes::One => Ok(Either::One(Ring::create(part, dev)?)),
        }
    }

    /// Finds the records of a log of kind `k`; it can grow only after a `turn`, or if it is of one flush. If recovery is sure to succeed whatever a crash left, it does; then a crash
    /// meanwhile changes nothing, and one later only leaves less to choose from.
    pub fn open<D: Disk>(part: Part, dev: &mut D, k: Flushes) -> (r: Result<(Either, Vec<Vec<u8>>), WalError>)
        requires
            part.ready(old(dev)@),
            holds_log(part),
        ensures
            part.steps(old(dev)@, final(dev)@, any()),
            final(dev)@.dead ==> r is Err,
            calls(old(dev)@, final(dev)@) <= k.opening(part.n as nat),
            either_sure(k, part.on(old(dev)@)) ==> part.steps(old(dev)@, final(dev)@, either_reopens(k, part.on(old(dev)@))),
            r matches Ok((j, recs)) ==> {
                let rs = recs@.map_values(|x: Vec<u8>| x@);
                &&& j.inv(final(dev)@)
                &&& j.part() == part
                &&& j.flushes() == k
                &&& j.settled() == (k is One)
                &&& either_sure(k, part.on(old(dev)@)) ==> j.sure()
                &&& k is Two ==> j.sure() == either_sure(k, part.on(old(dev)@))
                &&& j@.synced == rs
                &&& j@.buffered.len() == 0
                &&& rs.len() > 0
                &&& encode(rs).len() <= k.load() * j.cap()
                &&& either_sure(k, part.on(old(dev)@)) || !old(dev)@.faulty ==> either_could(k, part.on(old(dev)@), rs)
                &&& either_sure(k, part.on(old(dev)@)) ==> forall|img: Image| #[trigger]
                    part.on(final(dev)@).crash_image(img) ==> either_reopens(k, part.on(old(dev)@))(img)
            },
            r matches Err(e) ==> {
                &&& !(e is Full)
                &&& e is Io ==> old(dev)@.faulty
                &&& e is Corrupt ==> old(dev)@.faulty || !either_sure(k, part.on(old(dev)@))
            },
    {
        hide(journal_good);
        hide(journal_reads);
        hide(ring_good);
        hide(ring_reads);
        hide(either_could);
        hide(journal_could);
        hide(ring_could);
        hide(either_sure);
        hide(journal_sure);
        hide(ring_sure);
        hide(either_reopens);
        hide(journal_reopens);
        hide(ring_reopens);
        let ghost d0 = dev@;
        let ghost m = part.on(d0);
        proof {
            lemma_kinds(m);
        }
        match k {
            Flushes::Two => {
                let r = Journal::open(part, dev);
                proof {
                    if journal_sure(m) {
                        lemma_steps_as(part, d0, dev@, journal_reopens(m), either_reopens(k, m));
                    }
                }
                let (j, recs) = r?;
                Ok((Either::Two(j), recs))
            },
            Flushes::One => {
                let r = Ring::open(part, dev);
                proof {
                    if ring_sure(m) {
                        lemma_steps_as(part, d0, dev@, ring_reopens(m), either_reopens(k, m));
                    }
                }
                let (j, recs) = r?;
                Ok((Either::One(j), recs))
            },
        }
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
            r is Ok ==> old(self).flushes().blocks(encode(final(self)@.buffered).len()) <= old(self).room(),
            r is Err ==> final(self)@.buffered == old(self)@.buffered,
            r matches Err(e) ==> e is Full && !old(self).fits(rec@.len()),
    {
        let ghost d = choose|d: DiskState| #[trigger] self.inv(d) && !d.dead;
        match self {
            Either::Two(j) => {
                assert(j.inv(d));
                j.append(rec)
            },
            Either::One(j) => {
                assert(j.inv(d));
                j.append(rec)
            },
        }
    }

    /// Blocks not in use by synced records.
    pub fn free(&self) -> (r: u64)
        requires
            exists|d: DiskState| #[trigger] self.inv(d) && !d.dead,
        ensures
            r == self.room(),
    {
        let ghost d = choose|d: DiskState| #[trigger] self.inv(d) && !d.dead;
        match self {
            Either::Two(j) => {
                assert(j.inv(d));
                j.free()
            },
            Either::One(j) => {
                assert(j.inv(d));
                j.free()
            },
        }
    }

    /// Bytes that wait for a `sync`.
    pub fn waiting(&self) -> (r: usize)
        requires
            exists|d: DiskState| #[trigger] self.inv(d) && !d.dead,
        ensures
            r == encode(self@.buffered).len(),
    {
        let ghost d = choose|d: DiskState| #[trigger] self.inv(d) && !d.dead;
        match self {
            Either::Two(j) => {
                assert(j.inv(d));
                j.waiting()
            },
            Either::One(j) => {
                assert(j.inv(d));
                j.waiting()
            },
        }
    }

    pub fn idle(&self) -> (r: bool)
        requires
            exists|d: DiskState| #[trigger] self.inv(d) && !d.dead,
        ensures
            r == (self@.buffered.len() == 0),
    {
        let ghost d = choose|d: DiskState| #[trigger] self.inv(d) && !d.dead;
        match self {
            Either::Two(j) => {
                assert(j.inv(d));
                j.idle()
            },
            Either::One(j) => {
                assert(j.inv(d));
                j.idle()
            },
        }
    }

    /// Makes the buffered records durable, all at once, with as many flushes as the log is made for.
    pub fn sync<D: Disk>(&mut self, dev: &mut D) -> (r: Result<(), IoError>)
        requires
            old(self).inv(old(dev)@),
            old(self).settled(),
            !old(dev)@.dead,
        ensures
            final(self).inv(final(dev)@),
            final(self).same(*old(self)),
            final(dev)@.dead == (r is Err),
            calls(old(dev)@, final(dev)@) <= old(self).flushes().blocks(encode(old(self)@.buffered).len()) + old(self).flushes().ends(),
            r is Ok ==> final(self)@.synced == old(self)@.synced + old(self)@.buffered && final(self)@.buffered.len() == 0,
            r is Ok && old(self)@.buffered.len() > 0 ==> final(self).room() == old(self).room() - old(self).flushes().blocks(
                encode(old(self)@.buffered).len(),
            ),
            r is Err ==> old(dev)@.faulty,
            old(self).part().steps(
                old(dev)@,
                final(dev)@,
                |img: Image| either_yields(old(self).flushes(), img, old(self)@.synced, old(self)@.synced + old(self)@.buffered),
            ),
    {
        hide(journal_yields);
        hide(ring_yields);
        hide(either_yields);
        let ghost (d0, p, k) = (dev@, self.part(), self.flushes());
        let ghost (a, b) = (self@.synced, self@.synced + self@.buffered);
        let ghost y = |img: Image| either_yields(k, img, a, b);
        proof {
            assert forall|img: Image| #[trigger] either_yields(k, img, a, b) == match k {
                Flushes::Two => journal_yields(img, a, b),
                Flushes::One => ring_yields(img, a, b),
            } by {
                lemma_kind_yields(k, img, a, b);
            }
        }
        match self {
            Either::Two(j) => {
                let r = j.sync(dev);
                proof {
                    lemma_steps_as(p, d0, dev@, |img: Image| journal_yields(img, a, b), y);
                }
                r
            },
            Either::One(j) => {
                let r = j.sync(dev);
                proof {
                    lemma_steps_as(p, d0, dev@, |img: Image| ring_yields(img, a, b), y);
                }
                r
            },
        }
    }

    /// Replaces the log by one with the records `recs`, of the next generation, which the first record names, atomically. What was buffered is dropped.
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
            final(self).flushes() == old(self).flushes(),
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
                &&& final(self).room() == final(self).cap() - final(self).flushes().blocks(encode(rs).len())
            },
            calls(old(dev)@, final(dev)@) <= old(self).turn_calls(encode(recs@.map_values(|x: Vec<u8>| x@)).len()),
            old(self).part().steps(old(dev)@, final(dev)@, any()),
            old(self).sure() ==> old(self).part().steps(
                old(dev)@,
                final(dev)@,
                either_turns(old(self).flushes(), old(self).part().on(old(dev)@), recs@.map_values(|x: Vec<u8>| x@)),
            ),
    {
        hide(journal_turns);
        hide(ring_turns);
        hide(either_turns);
        let ghost (d0, p, k, sure) = (dev@, self.part(), self.flushes(), self.sure());
        let ghost rs = recs@.map_values(|x: Vec<u8>| x@);
        let ghost m = p.on(d0);
        proof {
            lemma_kinds(m);
        }
        match self {
            Either::Two(j) => {
                let r = j.turn(dev, recs);
                proof {
                    if sure {
                        lemma_steps_as(p, d0, dev@, journal_turns(m, rs), either_turns(k, m, rs));
                    }
                }
                r
            },
            Either::One(j) => {
                let r = j.turn(dev, recs);
                proof {
                    if sure {
                        lemma_steps_as(p, d0, dev@, ring_turns(m, rs), either_turns(k, m, rs));
                    }
                }
                r
            },
        }
    }
}

/// The same steps, said in other words.
proof fn lemma_steps_as(p: Part, a: DiskState, b: DiskState, y: spec_fn(Image) -> bool, z: spec_fn(Image) -> bool)
    requires
        p.steps(a, b, y),
        forall|img: Image| #[trigger] z(img) == y(img),
    ensures
        p.steps(a, b, z),
{
    assert forall|img: Image| #[trigger] y(img) implies z(img) by {
        assert(z(img) == y(img));
    }
    p.lemma_steps_weaken(a, b, y, z);
}

} // verus!
