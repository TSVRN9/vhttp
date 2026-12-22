//! A log of byte strings on blocks `start .. end` of a disk that grows by any number of blocks at once, and empties,
//! atomically, although a crash may leave anything in a block being written.
//!
//! The log alternates between a bit block, which says whether anything follows, and the data blocks of one batch, which say
//! themselves which is the last. To append, the batch and a bit block saying 0 are written after the last bit block and
//! synced; only then is that bit block overwritten with 1, and synced. A crash can leave garbage in it, but garbage reads
//! as 0 or 1 too, and both are right: the log before the append or after it. Nothing depends on a checksum noticing damage.
#[allow(unused_imports)]
use crate::crc::*;
use dbspec::disk::*;
use vstd::prelude::*;

verus! {

/// Payload bytes in a data block.
pub const DATA: usize = 4084;

pub type Image = Seq<Seq<u8>>;

// --- format ---

/// What a bit block says, by majority of three copies far apart: any content says something, and damage to one copy of a
/// block written whole changes nothing.
pub open spec fn bit(x: Seq<u8>) -> bool {
    let (a, b, c) = (x[0] == 1, x[2048] == 1, x[4095] == 1);
    (a && b) || (a && c) || (b && c)
}

pub open spec fn bit_block(b: bool) -> Seq<u8> {
    Seq::new(BLOCK as nat, |i: int| if b { 1u8 } else { 0u8 })
}

/// The length, whether another data block follows, the payload, zeros, the checksum.
pub open spec fn data_block(p: Seq<u8>, more: bool) -> Seq<u8> {
    seal(le32(p.len() as u32) + le32(if more { 1 } else { 0 }) + p + Seq::new((DATA - p.len()) as nat, |i: int| 0u8))
}

/// The payload of a data block and whether another follows.
pub open spec fn data_of(x: Seq<u8>) -> Option<(Seq<u8>, bool)> {
    if is_sealed(x) && un32(x, 0) <= DATA {
        Some((x.subrange(8, 8 + un32(x, 0)), un32(x, 4) == 1))
    } else {
        None
    }
}

pub open spec fn prepend(p: Seq<u8>, r: Option<(Seq<u8>, int)>) -> Option<(Seq<u8>, int)> {
    match r {
        Some((q, e)) => Some((p + q, e)),
        None => None,
    }
}

/// The batch whose next data block is `at`: its bytes and the bit block after it.
pub open spec fn batch(img: Image, at: int, end: int) -> Option<(Seq<u8>, int)>
    decreases end - at,
{
    if at >= end {
        None
    } else {
        match data_of(img[at]) {
            None => None,
            Some((p, more)) => if more {
                prepend(p, batch(img, at + 1, end))
            } else {
                Some((p, at + 1))
            },
        }
    }
}

/// The log from bit block `at` on: its bytes and its last bit block. `None`: not a log.
pub open spec fn scan(img: Image, at: int, end: int) -> Option<(Seq<u8>, int)>
    decreases end - at,
{
    if at >= end {
        None
    } else if !bit(img[at]) {
        Some((Seq::empty(), at))
    } else {
        match batch(img, at + 1, end) {
            None => None,
            Some((p, e)) => if e <= at || e >= end {
                None
            } else {
                prepend(p, scan(img, e, end))
            },
        }
    }
}

/// The bytes recovery finds in the log.
pub open spec fn log_bytes(img: Image, start: int, end: int) -> Option<Seq<u8>> {
    match scan(img, start, end) {
        Some((b, _)) => Some(b),
        None => None,
    }
}

/// Data blocks for `n` bytes.
pub open spec fn data_blocks(n: nat) -> nat {
    if n == 0 {
        1
    } else {
        (n + DATA - 1) as nat / DATA as nat
    }
}

// --- crashes ---

/// `t1` is `t0` and then states that satisfy `p`. This is how the operations of this crate say what a crash in their middle
/// does.
pub open spec fn grew(t0: Seq<DiskState>, t1: Seq<DiskState>, p: spec_fn(DiskState) -> bool) -> bool {
    &&& t0.len() <= t1.len()
    &&& forall|k: int| 0 <= k < t0.len() ==> #[trigger] t1[k] == t0[k]
    &&& forall|k: int| t0.len() <= k < t1.len() ==> p(#[trigger] t1[k])
}

/// After a crash in state `s` the log holds `a` or `b`.
pub open spec fn log_yields(s: DiskState, start: int, end: int, a: Seq<u8>, b: Seq<u8>) -> bool {
    forall|img: Image| #[trigger] crash_image(s, img) ==> log_bytes(img, start, end) == Some(a) || log_bytes(img, start, end) == Some(b)
}

/// Outside `start .. end`, `s` is `s0`, with no more blocks in flight.
pub open spec fn same_outside(s: DiskState, s0: DiskState, start: int, end: int) -> bool {
    &&& s.blocks.len() == s0.blocks.len()
    &&& forall|i: int|
        0 <= i < s.blocks.len() && !(start <= i < end) ==> #[trigger] s.blocks[i] == s0.blocks[i]
    &&& forall|i: int|
        0 <= i < s.blocks.len() && !(start <= i < end) && #[trigger] s.dirty.contains(i) ==> s0.dirty.contains(i)
}

/// The states an append from `a` to `b`, or a reset, goes through.
pub open spec fn log_step(s0: DiskState, start: int, end: int, a: Seq<u8>, b: Seq<u8>) -> spec_fn(DiskState) -> bool {
    |s: DiskState| log_yields(s, start, end, a, b) && same_outside(s, s0, start, end)
}

pub proof fn lemma_grew_refl(t: Seq<DiskState>, p: spec_fn(DiskState) -> bool)
    ensures
        grew(t, t, p),
{
}

pub proof fn lemma_grew_push(t0: Seq<DiskState>, t: Seq<DiskState>, s: DiskState, p: spec_fn(DiskState) -> bool)
    requires
        grew(t0, t, p),
        p(s),
    ensures
        grew(t0, t.push(s), p),
{
}

pub proof fn lemma_grew_trans(t0: Seq<DiskState>, t1: Seq<DiskState>, t2: Seq<DiskState>, p: spec_fn(DiskState) -> bool)
    requires
        grew(t0, t1, p),
        grew(t1, t2, p),
    ensures
        grew(t0, t2, p),
{
    assert forall|k: int| 0 <= k < t0.len() implies #[trigger] t2[k] == t0[k] by {
        assert(t1[k] == t0[k]);
    }
    assert forall|k: int| t0.len() <= k < t2.len() implies p(#[trigger] t2[k]) by {
        if k < t1.len() {
            assert(t2[k] == t1[k]);
        }
    }
}

// --- format lemmas ---

pub proof fn lemma_data_block(p: Seq<u8>, more: bool)
    requires
        p.len() <= DATA,
    ensures
        data_block(p, more).len() == BLOCK,
        data_of(data_block(p, more)) == Some((p, more)),
{
    let m = if more { 1u32 } else { 0u32 };
    let d = le32(p.len() as u32) + le32(m) + p + Seq::new((DATA - p.len()) as nat, |i: int| 0u8);
    let x = data_block(p, more);
    lemma_seal_is_sealed(d);
    assert(x.subrange(0, 4) =~= le32(p.len() as u32));
    assert(x.subrange(4, 8) =~= le32(m));
    lemma_un32(x, 0, p.len() as u32);
    lemma_un32(x, 4, m);
    assert(x.subrange(8, 8 + p.len() as int) =~= p);
}

/// Up to 4 consecutive damaged bytes do not change what a bit block says.
pub proof fn lemma_bit_damage(b: bool, y: Seq<u8>, k: int)
    requires
        y.len() == BLOCK,
        forall|i: int| 0 <= i < BLOCK && !(k <= i < k + 4) ==> #[trigger] y[i] == bit_block(b)[i],
    ensures
        bit(y) == b,
{
}

proof fn lemma_batch_after(img: Image, at: int, end: int)
    ensures
        batch(img, at, end) matches Some((_, e)) ==> at < e <= end,
    decreases end - at,
{
    if at < end {
        lemma_batch_after(img, at + 1, end);
    }
}

proof fn lemma_scan_after(img: Image, at: int, end: int)
    ensures
        scan(img, at, end) matches Some((_, e)) ==> at <= e < end && !bit(img[e]),
    decreases end - at,
{
    if at < end && bit(img[at]) {
        if let Some((_, e)) = batch(img, at + 1, end) {
            if at < e < end {
                lemma_scan_after(img, e, end);
            }
        }
    }
}

/// A batch is read from its own blocks only.
proof fn lemma_batch_frame(x: Image, y: Image, at: int, end: int)
    requires
        batch(x, at, end) matches Some((_, e)) && forall|i: int| at <= i < e ==> #[trigger] y[i] == x[i],
    ensures
        batch(y, at, end) == batch(x, at, end),
    decreases end - at,
{
    lemma_batch_after(x, at, end);
    assert(y[at] == x[at]);
    let (p, more) = data_of(x[at])->Some_0;
    if more {
        lemma_batch_after(x, at + 1, end);
        lemma_batch_frame(x, y, at + 1, end);
    }
}

/// A log that ends at bit block `e`, seen in an image `y` that agrees before `e`: if `y` says 0 at `e`, the same log.
proof fn lemma_scan_stop(x: Image, y: Image, at: int, end: int)
    requires
        scan(x, at, end) matches Some((_, e)) && !bit(y[e]) && forall|i: int| at <= i < e ==> #[trigger] y[i] == x[i],
    ensures
        scan(y, at, end) == scan(x, at, end),
    decreases end - at,
{
    lemma_scan_after(x, at, end);
    if bit(x[at]) {
        let (p, e1) = batch(x, at + 1, end)->Some_0;
        lemma_scan_after(x, e1, end);
        lemma_batch_after(x, at + 1, end);
        assert(y[at] == x[at]);
        lemma_batch_frame(x, y, at + 1, end);
        lemma_scan_stop(x, y, e1, end);
    }
}

/// And if `y` says 1 there and another batch and a 0 follow, the log with that batch.
proof fn lemma_scan_go(x: Image, y: Image, at: int, end: int)
    requires
        scan(x, at, end) matches Some((_, e)) && bit(y[e]) && (forall|i: int| at <= i < e ==> #[trigger] y[i] == x[i])
            && (batch(y, e + 1, end) matches Some((_, e2)) && e2 < end && !bit(y[e2])),
    ensures
        ({
            let (p, e) = scan(x, at, end)->Some_0;
            let (q, e2) = batch(y, e + 1, end)->Some_0;
            scan(y, at, end) == Some((p + q, e2))
        }),
    decreases end - at,
{
    lemma_scan_after(x, at, end);
    let (p, e) = scan(x, at, end)->Some_0;
    let (q, e2) = batch(y, e + 1, end)->Some_0;
    lemma_batch_after(y, e + 1, end);
    if bit(x[at]) {
        let (p1, e1) = batch(x, at + 1, end)->Some_0;
        let (p2, _) = scan(x, e1, end)->Some_0;
        lemma_scan_after(x, e1, end);
        lemma_batch_after(x, at + 1, end);
        assert(y[at] == x[at]);
        lemma_batch_frame(x, y, at + 1, end);
        lemma_scan_go(x, y, e1, end);
        assert(p1 + (p2 + q) =~= (p1 + p2) + q);
    } else {
        assert(scan(y, e2, end) == Some((Seq::<u8>::empty(), e2)));
        assert(q + Seq::<u8>::empty() =~= q);
        assert(Seq::<u8>::empty() + q =~= q);
    }
}

/// Piece `j` of `d`.
pub open spec fn piece(d: Seq<u8>, j: int) -> Seq<u8> {
    d.subrange(j * DATA, if (j + 1) * DATA < d.len() { (j + 1) * DATA } else { d.len() as int })
}

/// Every piece but the last is full.
proof fn lemma_piece(d: Seq<u8>, n: int, j: int)
    requires
        0 <= j < n,
        n == data_blocks(d.len()),
    ensures
        0 <= j * DATA <= d.len(),
        (j + 1 < n) == (j * DATA + DATA < d.len()),
        piece(d, j).len() <= DATA,
        j + 1 < n ==> piece(d, j) + d.skip((j + 1) * DATA) == d.skip(j * DATA),
        j + 1 == n ==> piece(d, j) == d.skip(j * DATA),
{
    let len = d.len() as int;
    if len > 0 {
        assert(n == (len + DATA - 1) / DATA as int);
    }
    if j + 1 < n {
        assert(piece(d, j) + d.skip((j + 1) * DATA) =~= d.skip(j * DATA));
    } else {
        assert(piece(d, j) =~= d.skip(j * DATA));
    }
}

/// Fewer bytes need no more blocks.
pub proof fn lemma_data_blocks_mono(m: nat, n: nat)
    requires
        m <= n,
    ensures
        data_blocks(m) <= data_blocks(n),
{
    assert((m + DATA - 1) / DATA as int <= (n + DATA - 1) / DATA as int) by (nonlinear_arith)
        requires
            m <= n,
            DATA == 4084,
    ;
}

pub proof fn lemma_data_blocks_le(n: nat, k: nat)
    requires
        n <= k * DATA,
        k > 0,
    ensures
        data_blocks(n) <= k,
{
    assert((n + DATA - 1) / DATA as int <= k) by (nonlinear_arith)
        requires
            n <= k * DATA,
            DATA == 4084,
    ;
}

/// The pieces of `d` written from block `at` on are a batch, seen here from piece `j`.
proof fn lemma_written(img: Image, at: int, end: int, d: Seq<u8>, n: int, j: int)
    requires
        0 <= j < n,
        n == data_blocks(d.len()),
        at + n <= end,
        forall|k: int| 0 <= k < n ==> #[trigger] img[at + k] == data_block(piece(d, k), k + 1 < n),
    ensures
        batch(img, at + j, end) == Some((d.skip(j * DATA), at + n)),
    decreases n - j,
{
    hide(data_block);
    hide(data_of);
    hide(piece);
    hide(data_blocks);
    lemma_piece(d, n, j);
    lemma_data_block(piece(d, j), j + 1 < n);
    assert(img[at + j] == data_block(piece(d, j), j + 1 < n));
    if j + 1 < n {
        lemma_written(img, at, end, d, n, j + 1);
        assert(at + j + 1 == at + (j + 1));
    }
}

/// A log whose blocks are all synced survives a crash.
proof fn lemma_settled(s: DiskState, start: int, end: int, a: Seq<u8>, e: int)
    requires
        0 <= start < end <= s.blocks.len(),
        scan(s.blocks, start, end) == Some((a, e)),
        forall|i: int| start <= i <= e ==> !s.dirty.contains(i),
    ensures
        log_yields(s, start, end, a, a),
{
    lemma_scan_after(s.blocks, start, end);
    assert forall|img: Image| #[trigger] crash_image(s, img) implies log_bytes(img, start, end) == Some(a) by {
        assert forall|i: int| start <= i <= e implies #[trigger] img[i] == s.blocks[i] by {}
        lemma_scan_stop(s.blocks, img, start, end);
    }
}

// --- code ---

pub enum LogError {
    /// The device failed.
    Io,
    /// Not a log.
    Corrupt,
}

/// A log on blocks `start .. end` of `dev`. The other blocks belong to whoever holds the log, through `read_other` and
/// `write_other`.
pub struct Log<D: Disk> {
    dev: D,
    crc: Crc,
    start: u64,
    end: u64,
    /// The last bit block.
    at: u64,
    bytes: Ghost<Seq<u8>>,
}

fn make_bit(b: bool) -> (r: Vec<u8>)
    ensures
        r@ == bit_block(b),
        r@.len() == BLOCK,
        bit(r@) == b,
{
    let v: u8 = if b { 1 } else { 0 };
    let r = vec![v; BLOCK];
    assert(r@ =~= bit_block(b));
    r
}

fn read_bit(x: &[u8]) -> (r: bool)
    requires
        x@.len() == BLOCK,
    ensures
        r == bit(x@),
{
    let (a, b, c) = (x[0] == 1, x[2048] == 1, x[4095] == 1);
    (a && b) || (a && c) || (b && c)
}

/// Appends bytes `from .. to` of `d`.
pub fn push_range(x: &mut Vec<u8>, d: &[u8], from: usize, to: usize)
    requires
        from <= to <= d@.len(),
    ensures
        final(x)@ == old(x)@ + d@.subrange(from as int, to as int),
{
    let ghost x0 = x@;
    let mut i = from;
    assert(x@ =~= x0 + d@.subrange(from as int, from as int));
    while i < to
        invariant
            from <= i <= to <= d@.len(),
            x@ == x0 + d@.subrange(from as int, i as int),
        decreases to - i,
    {
        x.push(d[i]);
        i += 1;
        assert(x@ =~= x0 + d@.subrange(from as int, i as int));
    }
}

/// `data_block` of bytes `from .. to` of `d`.
pub fn make_data(crc: &Crc, d: &[u8], from: usize, to: usize, more: bool) -> (r: Vec<u8>)
    requires
        crc.inv(),
        from <= to <= d@.len(),
        to - from <= DATA,
    ensures
        r@ == data_block(d@.subrange(from as int, to as int), more),
        r@.len() == BLOCK,
{
    let ghost p = d@.subrange(from as int, to as int);
    let ghost h = le32(p.len() as u32) + le32(if more { 1 } else { 0 }) + p;
    let mut x: Vec<u8> = Vec::with_capacity(BLOCK);
    push_le32(&mut x, (to - from) as u32);
    push_le32(&mut x, if more { 1 } else { 0 });
    push_range(&mut x, d, from, to);
    assert(x@ =~= h);
    assert(h.len() == 8 + p.len());
    while x.len() < BLOCK - 4
        invariant
            h.len() <= x@.len() <= BLOCK - 4,
            x@ == h + Seq::new((x@.len() - h.len()) as nat, |i: int| 0u8),
        decreases BLOCK - x@.len(),
    {
        x.push(0);
        assert(x@ =~= h + Seq::new((x@.len() - h.len()) as nat, |i: int| 0u8));
    }
    crc.seal(&mut x);
    proof {
        lemma_data_block(p, more);
    }
    x
}

/// The log from `at` on, `at` being a data block or a bit block.
spec fn rest(img: Image, at: int, end: int, in_batch: bool) -> Option<(Seq<u8>, int)> {
    if in_batch {
        match batch(img, at, end) {
            None => None,
            Some((p, e)) => prepend(p, scan(img, e, end)),
        }
    } else {
        scan(img, at, end)
    }
}

/// One data block read.
proof fn lemma_rest_data(img: Image, at: int, end: int, acc: Seq<u8>)
    requires
        at < end,
        data_of(img[at]) is Some,
    ensures
        ({
            let (p, more) = data_of(img[at])->Some_0;
            prepend(acc, rest(img, at, end, true)) == prepend(acc + p, rest(img, at + 1, end, more))
        }),
{
    let (p, more) = data_of(img[at])->Some_0;
    if more {
        if let Some((q, e)) = batch(img, at + 1, end) {
            if let Some((r, _)) = scan(img, e, end) {
                assert(acc + ((p + q) + r) =~= (acc + p) + (q + r));
            }
        }
    } else {
        if let Some((r, _)) = scan(img, at + 1, end) {
            assert(acc + (p + r) =~= (acc + p) + r);
        }
    }
}

impl<D: Disk> Log<D> {
    pub closed spec fn wf(&self) -> bool {
        &&& self.crc.inv()
        &&& self.trace().len() > 0
        &&& disk_wf(self.now())
        &&& self.start <= self.at < self.end <= self.now().blocks.len()
        &&& !self.dead() ==> {
            &&& scan(self.now().blocks, self.start as int, self.end as int) == Some((self.bytes@, self.at as int))
            &&& forall|i: int| self.start <= i <= self.at ==> !self.now().dirty.contains(i)
        }
    }

    pub closed spec fn trace(&self) -> Seq<DiskState> {
        self.dev.trace()
    }

    /// The state of the disk.
    pub open spec fn now(&self) -> DiskState {
        self.trace().last()
    }

    /// A write or sync failed: no method may be called.
    pub closed spec fn dead(&self) -> bool {
        self.dev.failed()
    }

    /// The bytes appended since the last reset.
    pub closed spec fn view(&self) -> Seq<u8> {
        self.bytes@
    }

    pub closed spec fn start(&self) -> int {
        self.start as int
    }

    pub closed spec fn end(&self) -> int {
        self.end as int
    }

    /// Blocks after the last bit block.
    pub closed spec fn room(&self) -> int {
        self.end - self.at - 1
    }

    pub open spec fn same_place(&self, o: &Log<D>) -> bool {
        self.start() == o.start() && self.end() == o.end() && self.now().blocks.len() == o.now().blocks.len()
    }

    /// What `wf` gives between calls.
    pub proof fn lemma_wf(&self)
        requires
            self.wf(),
        ensures
            self.trace().len() > 0,
            disk_wf(self.now()),
            0 <= self.start() < self.end() <= self.now().blocks.len(),
            0 <= self.room() < self.end() - self.start(),
            !self.dead() ==> log_yields(self.now(), self.start(), self.end(), self@, self@),
            !self.dead() ==> log_bytes(self.now().blocks, self.start(), self.end()) == Some(self@),
    {
        if !self.dead() {
            lemma_settled(self.now(), self.start(), self.end(), self@, self.at as int);
        }
    }

    pub fn room_exec(&self) -> (r: u64)
        requires
            self.wf(),
        ensures
            r == self.room(),
    {
        self.end - self.at - 1
    }

    pub fn len(&self) -> (r: u64)
        requires
            self.wf(),
        ensures
            r == self.now().blocks.len(),
    {
        self.dev.len()
    }

    /// Starts an empty log. A crash before it returns may leave no log.
    pub fn create(dev: D, start: u64, end: u64) -> (r: Result<Log<D>, IoError>)
        requires
            !dev.failed(),
            dev.trace().len() > 0,
            disk_wf(dev.trace().last()),
            start < end <= dev.trace().last().blocks.len(),
        ensures
            r matches Ok(l) ==> {
                &&& l.wf()
                &&& !l.dead()
                &&& l@.len() == 0
                &&& l.start() == start
                &&& l.end() == end
                &&& l.room() == end - start - 1
                &&& l.now().blocks == dev.trace().last().blocks.update(start as int, bit_block(false))
                &&& l.now().dirty.is_empty()
                &&& grew(dev.trace(), l.trace(), |s: DiskState| same_outside(s, dev.trace().last(), start as int, end as int))
            },
    {
        let mut dev = dev;
        let b = make_bit(false);
        dev.write(start, b.as_slice())?;
        dev.sync()?;
        Ok(Log { dev, crc: Crc::new(), start, end, at: start, bytes: Ghost(Seq::empty()) })
    }

    /// Finds the log a crash left, and its bytes. It syncs first, so that what it reads is durable, and writes nothing.
    pub fn open(dev: D, start: u64, end: u64) -> (r: Result<(Log<D>, Vec<u8>), LogError>)
        requires
            !dev.failed(),
            dev.trace().len() > 0,
            disk_wf(dev.trace().last()),
            start < end <= dev.trace().last().blocks.len(),
        ensures
            r matches Ok((l, b)) ==> {
                &&& l.wf()
                &&& !l.dead()
                &&& l@ == b@
                &&& l.start() == start
                &&& l.end() == end
                &&& log_bytes(dev.trace().last().blocks, start as int, end as int) == Some(b@)
                &&& l.trace() == dev.trace().push(DiskState { blocks: dev.trace().last().blocks, dirty: Set::empty() })
            },
            r matches Err(LogError::Corrupt) ==> log_bytes(dev.trace().last().blocks, start as int, end as int) is None,
    {
        let mut disk = dev;
        let ghost img = dev.trace().last().blocks;
        if disk.sync().is_err() {
            return Err(LogError::Io);
        }
        let ghost t1 = disk.trace();
        let crc = Crc::new();
        let mut out: Vec<u8> = Vec::new();
        let mut at = start;
        let mut in_batch = false;
        proof {
            let r = scan(img, start as int, end as int);
            if let Some((b, _)) = r {
                assert(Seq::<u8>::empty() + b =~= b);
            }
        }
        while at < end
            invariant
                img == dev.trace().last().blocks,
                disk.trace() == t1,
                !disk.failed(),
                t1 == dev.trace().push(DiskState { blocks: img, dirty: Set::empty() }),
                disk_wf(t1.last()),
                crc.inv(),
                start <= at <= end <= img.len(),
                scan(img, start as int, end as int) == prepend(out@, rest(img, at as int, end as int, in_batch)),
            decreases end - at,
        {
            let x = match disk.read(at) {
                Ok(x) => x,
                Err(_) => return Err(LogError::Io),
            };
            if in_batch {
                if !crc.check(x.as_slice(), BLOCK) {
                    assert(x@.take(BLOCK as int) =~= x@);
                    return Err(LogError::Corrupt);
                }
                assert(x@.take(BLOCK as int) =~= x@);
                let n = read_le32(x.as_slice(), 0) as usize;
                if n > DATA {
                    return Err(LogError::Corrupt);
                }
                let more = read_le32(x.as_slice(), 4) == 1;
                proof {
                    lemma_rest_data(img, at as int, end as int, out@);
                }
                push_range(&mut out, x.as_slice(), 8, 8 + n);
                in_batch = more;
            } else {
                if !read_bit(x.as_slice()) {
                    assert(out@ + Seq::<u8>::empty() =~= out@);
                    return Ok((Log { dev: disk, crc, start, end, at, bytes: Ghost(out@) }, out));
                }
                proof {
                    lemma_batch_after(img, at + 1, end as int);
                }
                in_batch = true;
            }
            at += 1;
        }
        Err(LogError::Corrupt)
    }

    /// Appends `data`, all of it or nothing, durably.
    pub fn append(&mut self, data: &[u8]) -> (r: Result<(), IoError>)
        requires
            old(self).wf(),
            !old(self).dead(),
            data_blocks(data@.len()) + 1 <= old(self).room(),
        ensures
            final(self).wf(),
            final(self).same_place(old(self)),
            final(self).dead() == (r is Err),
            r is Ok ==> final(self)@ == old(self)@ + data@,
            r is Ok ==> final(self).room() == old(self).room() - data_blocks(data@.len()) - 1,
            r is Ok ==> same_outside(final(self).now(), old(self).now(), old(self).start(), old(self).end()),
            grew(
                old(self).trace(),
                final(self).trace(),
                log_step(old(self).now(), old(self).start(), old(self).end(), old(self)@, old(self)@ + data@),
            ),
    {
        let ghost p = log_step(self.now(), self.start(), self.end(), self@, self@ + data@);
        let next = self.write_batch(data, Ghost(p))?;
        let ghost t1 = self.trace();
        let r = self.finish(next, Ghost(data@), Ghost(p));
        proof {
            lemma_grew_trans(old(self).trace(), t1, self.trace(), p);
        }
        r
    }

    /// Ends the batch with a 0 and makes both durable.
    fn finish(&mut self, next: u64, Ghost(data): Ghost<Seq<u8>>, Ghost(p): Ghost<spec_fn(DiskState) -> bool>) -> (r: Result<(), IoError>)
        requires
            old(self).wf(),
            !old(self).dead(),
            next == old(self).at + 1 + data_blocks(data.len()),
            next < old(self).end,
            exists|s0: DiskState| #[trigger]
                same_outside(old(self).now(), s0, old(self).start(), old(self).end()) && p == log_step(
                    s0,
                    old(self).start(),
                    old(self).end(),
                    old(self)@,
                    old(self)@ + data,
                ),
            batch(old(self).now().blocks, old(self).at + 1, old(self).end()) == Some((data, next as int)),
        ensures
            final(self).wf(),
            final(self).same_place(old(self)),
            final(self).dead() == (r is Err),
            r is Ok ==> final(self)@ == old(self)@ + data,
            r is Ok ==> final(self).at == next,
            r is Ok ==> same_outside(final(self).now(), old(self).now(), old(self).start(), old(self).end()),
            grew(old(self).trace(), final(self).trace(), p),
    {
        hide(data_blocks);
        hide(bit);
        hide(crash_image);
        let ghost a = self@;
        let ghost s1 = self.now();
        let zero = make_bit(false);
        let r = self.dev.write(next, zero.as_slice());
        proof {
            self.lemma_kept(s1, a);
            lemma_batch_frame(s1.blocks, self.now().blocks, self.at + 1, self.end());
            assert(log_yields(self.now(), self.start(), self.end(), a, a + data));
            assert(same_outside(self.now(), s1, self.start(), self.end()));
            assert(p(self.now()));
        }
        r?;
        self.dev.sync()?;
        proof {
            self.lemma_kept(s1, a);
            assert(log_yields(self.now(), self.start(), self.end(), a, a + data));
            assert(p(self.now()));
        }
        // everything after the bit is durable: let it in
        let ghost s3 = self.now();
        let one = make_bit(true);
        let at = self.at;
        let r = self.dev.write(at, one.as_slice());
        proof {
            lemma_let_in(s3, self.now(), self.start(), self.end(), a, data, at as int, next as int);
            assert(p(self.now()));
        }
        r?;
        self.dev.sync()?;
        self.at = next;
        self.bytes = Ghost(a + data);
        proof {
            lemma_settled(self.now(), self.start(), self.end(), a + data, next as int);
            assert(p(self.now()));
        }
        Ok(())
    }

    /// Writes after the last bit block leave the log alone.
    proof fn lemma_kept(&self, s1: DiskState, a: Seq<u8>)
        requires
            self.start <= self.at < self.end <= self.now().blocks.len(),
            scan(s1.blocks, self.start as int, self.end as int) == Some((a, self.at as int)),
            forall|i: int| self.start <= i <= self.at ==> #[trigger] self.now().blocks[i] == s1.blocks[i],
            forall|i: int| self.start <= i <= self.at ==> !self.now().dirty.contains(i),
        ensures
            scan(self.now().blocks, self.start as int, self.end as int) == Some((a, self.at as int)),
            forall|b: Seq<u8>| #[trigger] log_yields(self.now(), self.start(), self.end(), a, b),
    {
        lemma_scan_after(s1.blocks, self.start(), self.end());
        assert(self.now().blocks[self.at as int] == s1.blocks[self.at as int]);
        lemma_scan_stop(s1.blocks, self.now().blocks, self.start(), self.end());
        lemma_settled(self.now(), self.start(), self.end(), a, self.at as int);
    }

    /// Writes the data blocks of a batch after the last bit block, and returns the block after them.
    fn write_batch(&mut self, data: &[u8], Ghost(p): Ghost<spec_fn(DiskState) -> bool>) -> (r: Result<u64, IoError>)
        requires
            old(self).wf(),
            !old(self).dead(),
            data_blocks(data@.len()) + 1 <= old(self).room(),
            p == log_step(old(self).now(), old(self).start(), old(self).end(), old(self)@, old(self)@ + data@),
        ensures
            final(self).wf(),
            final(self).same_place(old(self)),
            final(self).dead() == (r is Err),
            final(self)@ == old(self)@,
            final(self).at == old(self).at,
            grew(old(self).trace(), final(self).trace(), p),
            same_outside(final(self).now(), old(self).now(), old(self).start(), old(self).end()),
            r matches Ok(e) ==> e == old(self).at + 1 + data_blocks(data@.len()) && batch(
                final(self).now().blocks,
                old(self).at + 1,
                old(self).end(),
            ) == Some((data@, e as int)),
    {
        hide(data_block);
        hide(crash_image);
        let ghost t0 = self.trace();
        let ghost s0 = self.now();
        let ghost n = data_blocks(data@.len()) as int;
        let base = self.at + 1;
        let mut off: usize = 0;
        let mut to: u64 = base;
        let ghost mut j: int = 0;
        let mut more = true;
        while more
            invariant
                self.wf(),
                !self.dead(),
                self.same_place(old(self)),
                self@ == old(self)@,
                self.at == old(self).at,
                s0 == old(self).now(),
                t0 == old(self).trace(),
                base == self.at + 1,
                p == log_step(s0, self.start(), self.end(), self@, self@ + data@),
                grew(t0, self.trace(), p),
                same_outside(self.now(), s0, self.start(), self.end()),
                n == data_blocks(data@.len()),
                base + n < self.end,
                0 <= j <= n,
                to == base + j,
                more ==> j < n && off == j * DATA && off <= data@.len(),
                !more ==> j == n,
                forall|k: int| 0 <= k < j ==> #[trigger] self.now().blocks[base + k] == data_block(piece(data@, k), k + 1 < n),
            decreases n - j,
        {
            let ghost s1 = self.now();
            let left = data.len() - off;
            let next = left > DATA;
            let stop = if next { off + DATA } else { data.len() };
            proof {
                lemma_piece(data@, n, j);
                assert(piece(data@, j) =~= data@.subrange(off as int, stop as int));
            }
            let x = make_data(&self.crc, data, off, stop, next);
            let r = self.dev.write(to, x.as_slice());
            proof {
                let s = self.now();
                self.lemma_kept(s1, self@);
                assert(log_yields(s, self.start(), self.end(), self@, self@ + data@));
                assert(same_outside(s, s0, self.start(), self.end()));
                assert(p(s));
                assert forall|k: int| 0 <= k < j + 1 implies #[trigger] s.blocks[base + k] == data_block(piece(data@, k), k + 1 < n) by {
                    if k < j {
                        assert(s1.blocks[base + k] == data_block(piece(data@, k), k + 1 < n));
                    }
                }
            }
            r?;
            off = stop;
            to += 1;
            more = next;
            proof {
                j = j + 1;
            }
        }
        proof {
            lemma_written(self.now().blocks, base as int, self.end(), data@, n, 0);
            assert(data@.skip(0) =~= data@);
        }
        Ok(to)
    }

    /// Empties the log.
    pub fn reset(&mut self) -> (r: Result<(), IoError>)
        requires
            old(self).wf(),
            !old(self).dead(),
        ensures
            final(self).wf(),
            final(self).same_place(old(self)),
            final(self).dead() == (r is Err),
            r is Ok ==> final(self)@.len() == 0 && final(self).room() == old(self).end() - old(self).start() - 1,
            r is Ok ==> same_outside(final(self).now(), old(self).now(), old(self).start(), old(self).end()),
            grew(
                old(self).trace(),
                final(self).trace(),
                log_step(old(self).now(), old(self).start(), old(self).end(), Seq::empty(), old(self)@),
            ),
    {
        let ghost s0 = self.now();
        let ghost b = self@;
        let ghost e = Seq::<u8>::empty();
        let ghost p = log_step(s0, self.start(), self.end(), Seq::empty(), b);
        let start = self.start;
        if self.at == start {
            assert(b =~= e) by {
                lemma_scan_empty(s0.blocks, start as int, self.end());
            }
            return Ok(());
        }
        let zero = make_bit(false);
        let r = self.dev.write(start, zero.as_slice());
        proof {
            let s = self.now();
            assert forall|img: Image| #[trigger] crash_image(s, img) implies log_bytes(img, start as int, self.end()) == Some(e)
                || log_bytes(img, start as int, self.end()) == Some(b) by {
                assert forall|i: int| start < i <= self.at implies #[trigger] img[i] == s0.blocks[i] by {
                    assert(s.blocks[i] == s0.blocks[i]);
                }
                if bit(img[start as int]) {
                    lemma_scan_same(s0.blocks, img, start as int, self.end());
                }
            }
            assert(p(s));
        }
        r?;
        self.dev.sync()?;
        self.at = start;
        self.bytes = Ghost(e);
        proof {
            lemma_settled(self.now(), start as int, self.end(), e, start as int);
            assert(p(self.now()));
        }
        Ok(())
    }

    /// Makes every block durable.
    pub fn sync(&mut self) -> (r: Result<(), IoError>)
        requires
            old(self).wf(),
            !old(self).dead(),
        ensures
            final(self).wf(),
            final(self).same_place(old(self)),
            final(self).dead() == (r is Err),
            final(self)@ == old(self)@,
            final(self).room() == old(self).room(),
            r is Ok ==> final(self).trace() == old(self).trace().push(DiskState { blocks: old(self).now().blocks, dirty: Set::empty() }),
            r is Err ==> final(self).trace() == old(self).trace(),
    {
        self.dev.sync()
    }

    pub fn read_other(&self, i: u64) -> (r: Result<Vec<u8>, IoError>)
        requires
            self.wf(),
            !self.dead(),
            i < self.now().blocks.len(),
        ensures
            r matches Ok(b) ==> b@ == self.now().blocks[i as int] && b@.len() == BLOCK,
    {
        self.dev.read(i)
    }

    /// Writes a block outside the log.
    pub fn write_other(&mut self, i: u64, b: &[u8]) -> (r: Result<(), IoError>)
        requires
            old(self).wf(),
            !old(self).dead(),
            i < old(self).now().blocks.len(),
            !(old(self).start() <= i < old(self).end()),
            b@.len() == BLOCK,
        ensures
            final(self).wf(),
            final(self).same_place(old(self)),
            final(self).dead() == (r is Err),
            final(self)@ == old(self)@,
            final(self).room() == old(self).room(),
            log_yields(final(self).now(), old(self).start(), old(self).end(), old(self)@, old(self)@),
            final(self).trace() == old(self).trace().push(
                DiskState { blocks: old(self).now().blocks.update(i as int, b@), dirty: old(self).now().dirty.insert(i as int) },
            ),
    {
        let ghost s0 = self.now();
        let r = self.dev.write(i, b);
        proof {
            let s = self.now();
            lemma_scan_after(s0.blocks, self.start(), self.end());
            assert forall|k: int| self.start <= k <= self.at implies s.blocks[k] == s0.blocks[k] by {}
            lemma_scan_stop(s0.blocks, s.blocks, self.start(), self.end());
            lemma_settled(s, self.start(), self.end(), self@, self.at as int);
        }
        r
    }
}

/// The deciding write. `s3` has the log `a` and after it, out of its reach, the batch `d` and a 0, all durable; `s` is `s3`
/// with a 1 written, durably or not, to the bit block between them.
proof fn lemma_let_in(s3: DiskState, s: DiskState, start: int, end: int, a: Seq<u8>, d: Seq<u8>, at: int, next: int)
    requires
        0 <= start <= at < next < end <= s3.blocks.len(),
        scan(s3.blocks, start, end) == Some((a, at)),
        batch(s3.blocks, at + 1, end) == Some((d, next)),
        !bit(s3.blocks[next]),
        s.blocks == s3.blocks.update(at, bit_block(true)),
        forall|i: int| s.dirty.contains(i) ==> i == at,
    ensures
        log_yields(s, start, end, a, a + d),
        scan(s.blocks, start, end) == Some((a + d, next)),
{
    assert(bit(bit_block(true)));
    assert forall|img: Image| #[trigger] crash_image(s, img) implies log_bytes(img, start, end) == Some(a) || log_bytes(
        img,
        start,
        end,
    ) == Some(a + d) by {
        assert forall|i: int| 0 <= i < s.blocks.len() && i != at implies #[trigger] img[i] == s3.blocks[i] by {
            assert(s.blocks[i] == s3.blocks[i]);
        }
        lemma_batch_frame(s3.blocks, img, at + 1, end);
        if bit(img[at]) {
            lemma_scan_go(s3.blocks, img, start, end);
        } else {
            lemma_scan_stop(s3.blocks, img, start, end);
        }
    }
    lemma_batch_frame(s3.blocks, s.blocks, at + 1, end);
    lemma_scan_go(s3.blocks, s.blocks, start, end);
}

proof fn lemma_scan_empty(img: Image, at: int, end: int)
    requires
        scan(img, at, end) matches Some((_, e)) && e == at,
    ensures
        scan(img, at, end) == Some((Seq::<u8>::empty(), at)),
{
    if bit(img[at]) {
        let (_, e1) = batch(img, at + 1, end)->Some_0;
        lemma_scan_after(img, e1, end);
    }
}

/// The same log in an image that agrees after the first bit block and says 1 there.
proof fn lemma_scan_same(x: Image, y: Image, at: int, end: int)
    requires
        scan(x, at, end) matches Some((_, e)) && at < e && bit(y[at]) && forall|i: int| at < i <= e ==> #[trigger] y[i] == x[i],
    ensures
        scan(y, at, end) == scan(x, at, end),
{
    lemma_scan_after(x, at, end);
    let (_, e1) = batch(x, at + 1, end)->Some_0;
    lemma_batch_after(x, at + 1, end);
    lemma_scan_after(x, e1, end);
    lemma_batch_frame(x, y, at + 1, end);
    lemma_scan_stop(x, y, e1, end);
}

} // verus!
