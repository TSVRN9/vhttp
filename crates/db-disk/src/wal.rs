//! The write-ahead log: records, buffered by `append` and made durable together by `sync`. A record is stored as its length
//! and its bytes.
#[allow(unused_imports)]
use crate::crc::*;
use crate::log::*;
#[allow(unused_imports)]
use dbspec::disk::*;
use vstd::prelude::*;

verus! {

pub type Records = Seq<Seq<u8>>;

// --- format ---

pub open spec fn frame(r: Seq<u8>) -> Seq<u8> {
    le32(r.len() as u32) + r
}

pub open spec fn encode(rs: Records) -> Seq<u8>
    decreases rs.len(),
{
    if rs.len() == 0 {
        Seq::empty()
    } else {
        encode(rs.drop_last()) + frame(rs.last())
    }
}

/// Every record is short enough for its length field.
pub open spec fn fit(rs: Records) -> bool {
    forall|i: int| 0 <= i < rs.len() ==> (#[trigger] rs[i]).len() <= u32::MAX
}

/// `d` is the encoding of `rs`.
pub open spec fn stores(d: Seq<u8>, rs: Records) -> bool {
    fit(rs) && encode(rs) == d
}

/// `d` is the encoding of some records.
pub open spec fn decodable(d: Seq<u8>) -> bool {
    exists|rs: Records| #[trigger] stores(d, rs)
}

/// The records recovery finds in blocks `start .. end`; `None`: not a log.
pub open spec fn records_in(img: Image, start: int, end: int) -> Option<Records> {
    match log_bytes(img, start, end) {
        Some(d) => if decodable(d) {
            Some(choose|rs: Records| #[trigger] stores(d, rs))
        } else {
            None
        },
        None => None,
    }
}

/// After a crash in state `s` recovery finds `a` or `b`.
pub open spec fn wal_yields(s: DiskState, start: int, end: int, a: Records, b: Records) -> bool {
    forall|img: Image| #[trigger]
        crash_image(s, img) ==> records_in(img, start, end) == Some(a) || records_in(img, start, end) == Some(b)
}

/// The states a sync from `a` to `b`, or a reset, goes through.
pub open spec fn wal_step(s0: DiskState, start: int, end: int, a: Records, b: Records) -> spec_fn(DiskState) -> bool {
    |s: DiskState| wal_yields(s, start, end, a, b) && same_outside(s, s0, start, end)
}

// --- format lemmas ---

pub proof fn lemma_encode_add(a: Records, b: Records)
    ensures
        encode(a + b) == encode(a) + encode(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(encode(a) + encode(b) =~= encode(a));
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        lemma_encode_add(a, b.drop_last());
        assert(encode(a) + encode(b) =~= encode(a) + encode(b.drop_last()) + frame(b.last()));
    }
}

/// The first record comes first.
proof fn lemma_encode_front(a: Records)
    requires
        a.len() > 0,
    ensures
        encode(a) == frame(a[0]) + encode(a.skip(1)),
{
    let one = seq![a[0]];
    lemma_encode_add(one, a.skip(1));
    assert(one + a.skip(1) =~= a);
    assert(one.drop_last() =~= Seq::empty());
    reveal_with_fuel(encode, 2);
    assert(encode(one) =~= frame(a[0]));
}

/// The bytes at the front of an encoding give its first record.
proof fn lemma_front(a: Records, n: u32)
    requires
        a.len() > 0,
        fit(a),
        encode(a).len() >= 4 ==> encode(a).take(4) == le32(n),
    ensures
        encode(a).len() >= 4 + a[0].len(),
        n == a[0].len(),
        encode(a).subrange(4, 4 + n as int) == a[0],
        encode(a).skip(4 + n as int) == encode(a.skip(1)),
{
    lemma_encode_front(a);
    let e = encode(a);
    assert(e.take(4) =~= le32(a[0].len() as u32));
    lemma_le32_inj(n, a[0].len() as u32);
    assert(e.subrange(4, 4 + n as int) =~= a[0]);
    assert(e.skip(4 + n as int) =~= encode(a.skip(1)));
}

pub proof fn lemma_encode_inj(a: Records, b: Records)
    requires
        fit(a),
        fit(b),
        encode(a) == encode(b),
    ensures
        a == b,
    decreases a.len(),
{
    if a.len() == 0 {
        if b.len() > 0 {
            lemma_encode_front(b);
        }
        assert(a =~= b);
    } else {
        lemma_encode_front(a);
        if b.len() > 0 {
            let n = a[0].len() as u32;
            assert(encode(a).take(4) =~= le32(n));
            lemma_front(a, n);
            lemma_front(b, n);
            lemma_encode_inj(a.skip(1), b.skip(1));
            assert(a =~= seq![a[0]] + a.skip(1));
            assert(b =~= seq![b[0]] + b.skip(1));
        }
    }
}

/// Bytes that are the encoding of `rs` are read as `rs`.
pub proof fn lemma_reads(img: Image, start: int, end: int, rs: Records)
    requires
        log_bytes(img, start, end) == Some(encode(rs)),
        fit(rs),
    ensures
        records_in(img, start, end) == Some(rs),
{
    let d = encode(rs);
    assert(stores(d, rs));
    let r = choose|r: Records| #[trigger] stores(d, r);
    lemma_encode_inj(r, rs);
}

proof fn lemma_yields(s: DiskState, start: int, end: int, a: Records, b: Records)
    requires
        log_yields(s, start, end, encode(a), encode(b)),
        fit(a),
        fit(b),
    ensures
        wal_yields(s, start, end, a, b),
{
    assert forall|img: Image| #[trigger] crash_image(s, img) implies records_in(img, start, end) == Some(a) || records_in(
        img,
        start,
        end,
    ) == Some(b) by {
        if log_bytes(img, start, end) == Some(encode(a)) {
            lemma_reads(img, start, end, a);
        } else {
            lemma_reads(img, start, end, b);
        }
    }
}

proof fn lemma_steps(t0: Seq<DiskState>, t1: Seq<DiskState>, s0: DiskState, start: int, end: int, a: Records, b: Records)
    requires
        grew(t0, t1, log_step(s0, start, end, encode(a), encode(b))),
        fit(a),
        fit(b),
    ensures
        grew(t0, t1, wal_step(s0, start, end, a, b)),
{
    let p = log_step(s0, start, end, encode(a), encode(b));
    let q = wal_step(s0, start, end, a, b);
    assert forall|k: int| t0.len() <= k < t1.len() implies q(#[trigger] t1[k]) by {
        assert(p(t1[k]));
        lemma_yields(t1[k], start, end, a, b);
    }
}

// --- code ---

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum WalError {
    /// The device failed, now or earlier.
    Io,
    /// Not a log, or a damaged one.
    Corrupt,
    /// The record does not fit.
    Full,
}

pub ghost struct WalView {
    /// Durable records since the last reset.
    pub synced: Records,
    /// Records appended since the last sync.
    pub buffered: Records,
}

pub struct Wal<D: Disk> {
    log: Log<D>,
    buf: Vec<u8>,
    synced: Ghost<Records>,
    buffered: Ghost<Records>,
}

/// The front of an encoding is a whole record, and what follows it an encoding.
proof fn lemma_decode_step(d: Seq<u8>, n: u32)
    requires
        decodable(d),
        d.len() > 0,
        d.len() >= 4 ==> d.take(4) == le32(n),
    ensures
        d.len() >= 4 + n,
        decodable(d.skip(4 + n as int)),
{
    let rs = choose|rs: Records| #[trigger] stores(d, rs);
    assert(rs.len() > 0);
    lemma_front(rs, n);
    assert(stores(d.skip(4 + n as int), rs.skip(1)));
}

/// One more record read.
proof fn lemma_decode_push(d: Seq<u8>, at: int, n: u32, rs: Records)
    requires
        0 <= at,
        at + 4 + n <= d.len(),
        stores(d.take(at), rs),
        d.subrange(at, at + 4) == le32(n),
    ensures
        stores(d.take(at + 4 + n), rs.push(d.subrange(at + 4, at + 4 + n))),
{
    let x = d.subrange(at + 4, at + 4 + n);
    assert(rs.push(x).drop_last() =~= rs);
    assert(d.take(at + 4 + n) =~= d.take(at) + (d.subrange(at, at + 4) + x));
}

/// The records in `d`; `None` if it is not an encoding.
fn decode(d: &[u8]) -> (r: Option<Vec<Vec<u8>>>)
    ensures
        r matches Some(v) ==> stores(d@, v@.map_values(|x: Vec<u8>| x@)),
        r is None ==> !decodable(d@),
{
    let mut out: Vec<Vec<u8>> = Vec::new();
    let mut at: usize = 0;
    let ghost mut rs: Records = Seq::empty();
    assert(d@.take(0) =~= Seq::empty());
    assert(d@.skip(0) =~= d@);
    while at < d.len()
        invariant
            at <= d@.len(),
            rs =~= out@.map_values(|x: Vec<u8>| x@),
            stores(d@.take(at as int), rs),
            decodable(d@) ==> decodable(d@.skip(at as int)),
        decreases d@.len() - at,
    {
        let ghost rest = d@.skip(at as int);
        if d.len() - at < 4 {
            proof {
                if decodable(d@) {
                    lemma_decode_step(rest, 0);
                }
            }
            return None;
        }
        let n32 = read_le32(d, at);
        let n = n32 as usize;
        assert(rest.take(4) =~= d@.subrange(at as int, at + 4));
        proof {
            if decodable(d@) {
                lemma_decode_step(rest, n32);
                assert(rest.skip(4 + n32 as int) =~= d@.skip(at + 4 + n32));
            }
        }
        if d.len() - at - 4 < n {
            return None;
        }
        let mut x: Vec<u8> = Vec::with_capacity(n);
        push_range(&mut x, d, at + 4, at + 4 + n);
        proof {
            lemma_decode_push(d@, at as int, n32, rs);
            assert(x@ =~= d@.subrange(at + 4, at + 4 + n));
            rs = rs.push(x@);
        }
        out.push(x);
        at = at + 4 + n;
    }
    assert(d@.take(at as int) =~= d@);
    Some(out)
}

impl<D: Disk> Wal<D> {
    pub closed spec fn wf(&self) -> bool {
        &&& self.log.wf()
        &&& self.buf@ == encode(self.buffered@)
        &&& fit(self.buffered@)
        &&& !self.dead() ==> {
            &&& stores(self.log@, self.synced@)
            &&& self.buf@.len() > 0 ==> data_blocks(self.buf@.len()) + 1 <= self.room()
        }
    }

    pub closed spec fn trace(&self) -> Seq<DiskState> {
        self.log.trace()
    }

    /// The state of the disk.
    pub open spec fn now(&self) -> DiskState {
        self.trace().last()
    }

    /// The disk failed: no method may be called.
    pub closed spec fn dead(&self) -> bool {
        self.log.dead()
    }

    pub closed spec fn view(&self) -> WalView {
        WalView { synced: self.synced@, buffered: self.buffered@ }
    }

    /// The log's blocks are `start() .. end()`.
    pub closed spec fn start(&self) -> int {
        self.log.start()
    }

    pub closed spec fn end(&self) -> int {
        self.log.end()
    }

    /// Blocks not yet used by synced records.
    pub closed spec fn room(&self) -> int {
        self.log.room()
    }

    pub open spec fn same_place(&self, o: &Wal<D>) -> bool {
        self.start() == o.start() && self.end() == o.end() && self.now().blocks.len() == o.now().blocks.len()
    }

    /// A record of `n` bytes can be appended.
    pub open spec fn fits(&self, n: nat) -> bool {
        &&& n <= u32::MAX
        &&& encode(self@.buffered).len() + 4 + n + DATA <= usize::MAX
        &&& data_blocks(encode(self@.buffered).len() + 4 + n) + 1 <= self.room()
    }

    /// What holds between calls: a crash loses the buffered records and nothing else.
    pub proof fn lemma_wf(&self)
        requires
            self.wf(),
        ensures
            self.trace().len() > 0,
            disk_wf(self.now()),
            0 <= self.start() < self.end() <= self.now().blocks.len(),
            0 <= self.room() < self.end() - self.start(),
            fit(self@.buffered),
            !self.dead() ==> fit(self@.synced),
            !self.dead() ==> wal_yields(self.now(), self.start(), self.end(), self@.synced, self@.synced),
            !self.dead() ==> records_in(self.now().blocks, self.start(), self.end()) == Some(self@.synced),
    {
        self.log.lemma_wf();
        if !self.dead() {
            lemma_yields(self.now(), self.start(), self.end(), self@.synced, self@.synced);
            lemma_reads(self.now().blocks, self.start(), self.end(), self@.synced);
        }
    }

    /// Starts an empty log on blocks `start .. end`. A crash before it returns may leave no log there.
    pub fn create(dev: D, start: u64, end: u64) -> (r: Result<Wal<D>, IoError>)
        requires
            !dev.failed(),
            dev.trace().len() > 0,
            disk_wf(dev.trace().last()),
            start < end <= dev.trace().last().blocks.len(),
        ensures
            r matches Ok(w) ==> {
                &&& w.wf()
                &&& !w.dead()
                &&& w@.synced.len() == 0
                &&& w@.buffered.len() == 0
                &&& w.start() == start
                &&& w.end() == end
                &&& w.room() == end - start - 1
                &&& w.now().dirty.is_empty()
                &&& same_outside(w.now(), dev.trace().last(), start as int, end as int)
            },
    {
        let log = Log::create(dev, start, end)?;
        assert(log@ =~= encode(Seq::empty()));
        Ok(Wal { log, buf: Vec::new(), synced: Ghost(Seq::empty()), buffered: Ghost(Seq::empty()) })
    }

    /// Recovery: the records on blocks `start .. end`, all durable from now on. It changes no block.
    pub fn open(dev: D, start: u64, end: u64) -> (r: Result<(Wal<D>, Vec<Vec<u8>>), WalError>)
        requires
            !dev.failed(),
            dev.trace().len() > 0,
            disk_wf(dev.trace().last()),
            start < end <= dev.trace().last().blocks.len(),
        ensures
            r matches Ok((w, recs)) ==> {
                &&& w.wf()
                &&& !w.dead()
                &&& w@.synced == recs@.map_values(|x: Vec<u8>| x@)
                &&& w@.buffered.len() == 0
                &&& w.start() == start
                &&& w.end() == end
                &&& records_in(dev.trace().last().blocks, start as int, end as int) == Some(w@.synced)
                &&& w.trace() == dev.trace().push(DiskState { blocks: dev.trace().last().blocks, dirty: Set::empty() })
            },
            r matches Err(WalError::Corrupt) ==> records_in(dev.trace().last().blocks, start as int, end as int) is None,
            !(r matches Err(WalError::Full)),
    {
        let ghost img = dev.trace().last().blocks;
        match Log::open(dev, start, end) {
            Ok((log, d)) => match decode(d.as_slice()) {
                Some(recs) => {
                    let ghost rs = recs@.map_values(|x: Vec<u8>| x@);
                    proof {
                        lemma_reads(img, start as int, end as int, rs);
                    }
                    Ok((Wal { log, buf: Vec::new(), synced: Ghost(rs), buffered: Ghost(Seq::empty()) }, recs))
                },
                None => Err(WalError::Corrupt),
            },
            Err(LogError::Io) => Err(WalError::Io),
            Err(LogError::Corrupt) => Err(WalError::Corrupt),
        }
    }

    /// Adds a record to the next batch. Nothing reaches the disk.
    pub fn append(&mut self, rec: &[u8]) -> (r: Result<(), WalError>)
        requires
            old(self).wf(),
            !old(self).dead(),
        ensures
            final(self).wf(),
            !final(self).dead(),
            final(self).same_place(old(self)),
            final(self).trace() == old(self).trace(),
            final(self).room() == old(self).room(),
            final(self)@.synced == old(self)@.synced,
            r is Ok ==> final(self)@.buffered == old(self)@.buffered.push(rec@),
            r matches Err(e) ==> e is Full && !old(self).fits(rec@.len()) && final(self)@.buffered == old(self)@.buffered,
    {
        let n = rec.len();
        if n > u32::MAX as usize || n > usize::MAX - 4 - DATA || self.buf.len() > usize::MAX - 4 - DATA - n {
            return Err(WalError::Full);
        }
        let total = self.buf.len() + 4 + n;
        if ((total + DATA - 1) / DATA) as u64 >= self.log.room_exec() {
            return Err(WalError::Full);
        }
        let ghost b0 = self.buffered@;
        push_le32(&mut self.buf, n as u32);
        push_range(&mut self.buf, rec, 0, n);
        self.buffered = Ghost(b0.push(rec@));
        proof {
            assert(rec@.subrange(0, n as int) =~= rec@);
            assert(b0.push(rec@).drop_last() =~= b0);
            assert(self.buf@ =~= encode(b0) + frame(rec@));
        }
        Ok(())
    }

    /// Makes every buffered record durable, all at once.
    pub fn sync(&mut self) -> (r: Result<(), IoError>)
        requires
            old(self).wf(),
            !old(self).dead(),
        ensures
            final(self).wf(),
            final(self).dead() == (r is Err),
            final(self).same_place(old(self)),
            r is Ok ==> final(self)@.synced == old(self)@.synced + old(self)@.buffered && final(self)@.buffered.len() == 0,
            r is Ok ==> same_outside(final(self).now(), old(self).now(), old(self).start(), old(self).end()),
            r is Ok && old(self)@.buffered.len() > 0 ==> final(self).room() == old(self).room() - data_blocks(
                encode(old(self)@.buffered).len(),
            ) - 1,
            grew(
                old(self).trace(),
                final(self).trace(),
                wal_step(
                    old(self).now(),
                    old(self).start(),
                    old(self).end(),
                    old(self)@.synced,
                    old(self)@.synced + old(self)@.buffered,
                ),
            ),
    {
        let ghost a = self.synced@;
        let ghost b = a + self.buffered@;
        proof {
            self.log.lemma_wf();
        }
        if self.buf.len() == 0 {
            proof {
                if self.buffered@.len() > 0 {
                    lemma_encode_front(self.buffered@);
                }
                assert(b =~= a);
            }
            return Ok(());
        }
        proof {
            lemma_encode_add(a, self.buffered@);
        }
        let r = self.log.append(self.buf.as_slice());
        proof {
            lemma_steps(old(self).trace(), self.trace(), old(self).now(), self.start(), self.end(), a, b);
        }
        r?;
        self.buf = Vec::new();
        self.synced = Ghost(b);
        self.buffered = Ghost(Seq::empty());
        Ok(())
    }

    /// Forgets the synced records, all at once: for after a checkpoint has made them unnecessary.
    pub fn reset(&mut self) -> (r: Result<(), IoError>)
        requires
            old(self).wf(),
            !old(self).dead(),
        ensures
            final(self).wf(),
            final(self).dead() == (r is Err),
            final(self).same_place(old(self)),
            final(self)@.buffered == old(self)@.buffered,
            r is Ok ==> final(self)@.synced.len() == 0 && final(self).room() == old(self).end() - old(self).start() - 1,
            r is Ok ==> same_outside(final(self).now(), old(self).now(), old(self).start(), old(self).end()),
            grew(
                old(self).trace(),
                final(self).trace(),
                wal_step(old(self).now(), old(self).start(), old(self).end(), Seq::empty(), old(self)@.synced),
            ),
    {
        proof {
            self.log.lemma_wf();
        }
        let r = self.log.reset();
        proof {
            lemma_steps(old(self).trace(), self.trace(), old(self).now(), self.start(), self.end(), Seq::empty(), old(self)@.synced);
        }
        r?;
        assert(self.log@ =~= encode(Seq::empty()));
        self.synced = Ghost(Seq::empty());
        Ok(())
    }

    /// Makes every block written by `write_other` durable.
    pub fn sync_others(&mut self) -> (r: Result<(), IoError>)
        requires
            old(self).wf(),
            !old(self).dead(),
        ensures
            final(self).wf(),
            final(self).dead() == (r is Err),
            final(self).same_place(old(self)),
            final(self)@ == old(self)@,
            final(self).room() == old(self).room(),
            r is Ok ==> final(self).trace() == old(self).trace().push(
                DiskState { blocks: old(self).now().blocks, dirty: Set::empty() },
            ),
            r is Err ==> final(self).trace() == old(self).trace(),
    {
        self.log.sync()
    }

    pub fn read_other(&self, i: u64) -> (r: Result<Vec<u8>, IoError>)
        requires
            self.wf(),
            !self.dead(),
            i < self.now().blocks.len(),
        ensures
            r matches Ok(b) ==> b@ == self.now().blocks[i as int] && b@.len() == BLOCK,
    {
        self.log.read_other(i)
    }

    /// Writes a block outside the log, durable only after `sync_others`, or any `sync` that is not empty.
    pub fn write_other(&mut self, i: u64, b: &[u8]) -> (r: Result<(), IoError>)
        requires
            old(self).wf(),
            !old(self).dead(),
            i < old(self).now().blocks.len(),
            !(old(self).start() <= i < old(self).end()),
            b@.len() == BLOCK,
        ensures
            final(self).wf(),
            final(self).dead() == (r is Err),
            final(self).same_place(old(self)),
            final(self)@ == old(self)@,
            final(self).room() == old(self).room(),
            wal_yields(final(self).now(), old(self).start(), old(self).end(), old(self)@.synced, old(self)@.synced),
            final(self).trace() == old(self).trace().push(
                DiskState { blocks: old(self).now().blocks.update(i as int, b@), dirty: old(self).now().dirty.insert(i as int) },
            ),
    {
        let r = self.log.write_other(i, b);
        proof {
            lemma_yields(self.now(), self.start(), self.end(), self@.synced, self@.synced);
        }
        r
    }

    pub fn len(&self) -> (r: u64)
        requires
            self.wf(),
        ensures
            r == self.now().blocks.len(),
    {
        self.log.len()
    }

    pub fn room_exec(&self) -> (r: u64)
        requires
            self.wf(),
        ensures
            r == self.room(),
    {
        self.log.room_exec()
    }
}

} // verus!
