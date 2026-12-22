//! The write-ahead log: records, buffered by `append` and made durable together by `sync`. A record is stored as its length
//! and its bytes; the records of a log are the concatenation of its pages.
#[allow(unused_imports)]
use crate::crc::*;
#[allow(unused_imports)]
use crate::disk::*;
#[allow(unused_imports)]
use crate::log::*;
use crate::part::*;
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

/// The bytes of the pages, in order.
pub open spec fn flat(ps: Seq<Seq<u8>>) -> Seq<u8>
    decreases ps.len(),
{
    if ps.len() == 0 {
        Seq::empty()
    } else {
        flat(ps.drop_last()) + ps.last()
    }
}

/// The pages `ps` hold the records `rs`.
pub open spec fn stores(ps: Seq<Seq<u8>>, rs: Records) -> bool {
    fit(rs) && flat(ps) == encode(rs)
}

/// The pages hold some records.
pub open spec fn says(ps: Seq<Seq<u8>>) -> bool {
    exists|rs: Records| stores(ps, rs)
}

/// Recovery of `img` may yield `rs`.
pub open spec fn recovers(img: Image, rs: Records) -> bool {
    exists|ps: Seq<Seq<u8>>| #[trigger] holds(img, ps) && stores(ps, rs)
}

/// Recovery of `img` succeeds.
pub open spec fn wal_good(img: Image) -> bool {
    &&& good(img)
    &&& forall|ps: Seq<Seq<u8>>| #[trigger] holds(img, ps) ==> says(ps)
}

/// The pages hold at least one record.
pub open spec fn tells(ps: Seq<Seq<u8>>) -> bool {
    exists|rs: Records| #[trigger] stores(ps, rs) && rs.len() > 0
}

/// Whichever way it is read as not empty, the log holds a record.
pub open spec fn full(img: Image) -> bool {
    forall|ps: Seq<Seq<u8>>| #[trigger] holds(img, ps) && ps.len() > 0 ==> tells(ps)
}

/// The log can be read as `rs`, which are not none.
pub open spec fn gives(img: Image, rs: Records) -> bool {
    exists|ps: Seq<Seq<u8>>| #[trigger] holds(img, ps) && ps.len() > 0 && stores(ps, rs) && rs.len() > 0
}

/// Recovery that succeeds yields something.
pub proof fn lemma_good_recovers(img: Image) -> (rs: Records)
    requires
        wal_good(img),
    ensures
        recovers(img, rs),
{
    let ps = lemma_good_holds(img);
    choose|rs: Records| stores(ps, rs)
}

/// Recovery of `img` succeeds and yields `a` or `b`.
pub open spec fn wal_yields(img: Image, a: Records, b: Records) -> bool {
    &&& wal_good(img)
    &&& forall|r: Records| #[trigger] recovers(img, r) ==> r == a || r == b
}

/// Whatever a crash at `m` leaves, recovery succeeds.
pub open spec fn wal_sure(m: Media) -> bool {
    forall|img: Image| #[trigger] m.crash_image(img) ==> wal_good(img)
}

/// After a crash at `m` recovery may yield `rs`.
pub open spec fn wal_could(m: Media, rs: Records) -> bool {
    exists|base: Image| #[trigger] m.crash_image(base) && recovers(base, rs)
}

/// The generation the first of `rs` names, with which a log of them starts.
pub open spec fn gen_rec(rs: Records) -> u32 {
    num4(rs[0].take(4))
}

/// `wal_yields`, and if the log can be read as not empty it is of generation `g`.
pub open spec fn wal_turns(img: Image, a: Records, b: Records, g: u32) -> bool {
    &&& wal_yields(img, a, b)
    &&& full(img)
    &&& starts(img) ==> gen_in(img) == g
}

// --- format lemmas ---

proof fn lemma_flat_len(ps: Seq<Seq<u8>>)
    requires
        forall|i: int| 0 <= i < ps.len() ==> (#[trigger] ps[i]).len() <= DATA,
    ensures
        flat(ps).len() <= DATA * ps.len(),
    decreases ps.len(),
{
    if ps.len() > 0 {
        let t = ps.drop_last();
        assert forall|i: int| 0 <= i < t.len() implies (#[trigger] t[i]).len() <= DATA by {
            assert(t[i] == ps[i]);
        }
        lemma_flat_len(t);
        assert(ps[ps.len() - 1].len() <= DATA);
    }
}

proof fn lemma_flat_add(a: Seq<Seq<u8>>, b: Seq<Seq<u8>>)
    ensures
        flat(a + b) == flat(a) + flat(b),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(flat(a) + flat(b) =~= flat(a));
    } else {
        assert((a + b).drop_last() =~= a + b.drop_last());
        lemma_flat_add(a, b.drop_last());
        assert(flat(a) + flat(b) =~= flat(a) + flat(b.drop_last()) + b.last());
    }
}

proof fn lemma_flat_one(p: Seq<u8>)
    ensures
        flat(seq![p]) == p,
{
    assert(seq![p].drop_last() =~= Seq::empty());
    reveal_with_fuel(flat, 2);
    assert(flat(seq![p]) =~= p);
}

proof fn lemma_flat_chunks(d: Seq<u8>)
    ensures
        flat(chunks(d)) == d,
    decreases d.len(),
{
    if d.len() <= DATA {
        lemma_flat_one(d);
    } else {
        let (h, t) = (d.take(DATA as int), d.skip(DATA as int));
        lemma_flat_chunks(t);
        lemma_flat_add(seq![h], chunks(t));
        lemma_flat_one(h);
        assert(h + t =~= d);
    }
}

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

proof fn lemma_yields(img: Image, pa: Seq<Seq<u8>>, pb: Seq<Seq<u8>>, a: Records, b: Records)
    requires
        yields(img, pa, pb),
        stores(pa, a),
        stores(pb, b),
    ensures
        wal_yields(img, a, b),
{
    assert forall|ps: Seq<Seq<u8>>| #[trigger] holds(img, ps) implies says(ps) by {
        assert(stores(ps, if ps == pa { a } else { b }));
    }
    assert forall|r: Records| #[trigger] recovers(img, r) implies r == a || r == b by {
        let ps = choose|ps: Seq<Seq<u8>>| #[trigger] holds(img, ps) && stores(ps, r);
        if ps == pa {
            lemma_encode_inj(r, a);
        } else {
            lemma_encode_inj(r, b);
        }
    }
}

proof fn lemma_turns(img: Image, pa: Seq<Seq<u8>>, pb: Seq<Seq<u8>>, a: Records, b: Records, g: u32)
    requires
        yields(img, pa, pb),
        stores(pa, a),
        stores(pb, b),
        pa.len() > 0 ==> gen_of(pa[0]) == g && a.len() > 0,
        pb.len() > 0 ==> gen_of(pb[0]) == g && b.len() > 0,
    ensures
        wal_turns(img, a, b, g),
{
    lemma_yields(img, pa, pb, a, b);
    let ps = lemma_good_holds(img);
    lemma_begins(img, ps);
    assert forall|ps: Seq<Seq<u8>>| #[trigger] holds(img, ps) && ps.len() > 0 implies tells(ps) by {
        assert(stores(ps, if ps == pa { a } else { b }));
    }
}

/// A log that can be read as empty may yield nothing.
pub proof fn lemma_may_be_empty(img: Image)
    requires
        good(img),
        empties(img),
    ensures
        recovers(img, Seq::empty()),
{
    lemma_empties(img);
    assert(stores(Seq::empty(), Seq::empty()));
}

/// Pages hold one list of records.
pub proof fn lemma_one_reading(ps: Seq<Seq<u8>>, a: Records, b: Records)
    requires
        stores(ps, a),
        stores(ps, b),
    ensures
        a == b,
{
    lemma_encode_inj(a, b);
}

/// The first record is at the front of the first page.
proof fn lemma_gen_rec(rs: Records)
    requires
        rs.len() > 0,
        rs[0].len() >= 4,
    ensures
        gen_of(chunks(encode(rs))[0]) == gen_rec(rs),
{
    lemma_encode_front(rs);
    let e = encode(rs);
    let p = chunks(e)[0];
    if e.len() <= DATA {
        assert(p == e);
    } else {
        assert(p =~= e.take(DATA as int));
    }
    assert(p.subrange(4, 8) =~= rs[0].take(4));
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

/// The log on its part of a device, which is passed to every call that needs it.
pub struct Wal {
    log: Log,
    buf: Vec<u8>,
    synced: Ghost<Records>,
    buffered: Ghost<Records>,
}

/// `d` is the encoding of some records.
pub open spec fn decodable(d: Seq<u8>) -> bool {
    exists|rs: Records| #[trigger] stores_bytes(d, rs)
}

pub open spec fn stores_bytes(d: Seq<u8>, rs: Records) -> bool {
    fit(rs) && encode(rs) == d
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
    let rs = choose|rs: Records| #[trigger] stores_bytes(d, rs);
    assert(rs.len() > 0);
    lemma_front(rs, n);
    assert(stores_bytes(d.skip(4 + n as int), rs.skip(1)));
}

/// One more record read.
proof fn lemma_decode_push(d: Seq<u8>, at: int, n: u32, rs: Records)
    requires
        0 <= at,
        at + 4 + n <= d.len(),
        stores_bytes(d.take(at), rs),
        d.subrange(at, at + 4) == le32(n),
    ensures
        stores_bytes(d.take(at + 4 + n), rs.push(d.subrange(at + 4, at + 4 + n))),
{
    let x = d.subrange(at + 4, at + 4 + n);
    assert(rs.push(x).drop_last() =~= rs);
    assert(d.take(at + 4 + n) =~= d.take(at) + (d.subrange(at, at + 4) + x));
}

/// The records in `d`; `None` if it is not an encoding.
fn decode(d: &[u8]) -> (r: Option<Vec<Vec<u8>>>)
    ensures
        r matches Some(v) ==> stores_bytes(d@, v@.map_values(|x: Vec<u8>| x@)),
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
            stores_bytes(d@.take(at as int), rs),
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

/// Appends bytes `from .. to` of `d`.
fn push_range(x: &mut Vec<u8>, d: &[u8], from: usize, to: usize)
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

/// The records in the pages of a log, if they hold any.
pub fn records_in(ps: &Vec<Vec<u8>>) -> (r: Option<Vec<Vec<u8>>>)
    ensures
        r matches Some(v) ==> stores(ps@.map_values(|x: Vec<u8>| x@), v@.map_values(|x: Vec<u8>| x@)),
        r is None ==> !says(ps@.map_values(|x: Vec<u8>| x@)),
{
    let d = concat(ps);
    let r = decode(d.as_slice());
    proof {
        if r is None {
            let v = ps@.map_values(|x: Vec<u8>| x@);
            if says(v) {
                let rs = choose|rs: Records| stores(v, rs);
                assert(stores_bytes(d@, rs));
            }
        }
    }
    r
}

/// No more bytes than the pages have.
pub proof fn lemma_stored_len(ps: Seq<Seq<u8>>, rs: Records)
    requires
        stores(ps, rs),
        forall|i: int| 0 <= i < ps.len() ==> (#[trigger] ps[i]).len() <= DATA,
    ensures
        encode(rs).len() <= DATA * ps.len(),
{
    lemma_flat_len(ps);
}

fn concat(ps: &Vec<Vec<u8>>) -> (r: Vec<u8>)
    ensures
        r@ == flat(ps@.map_values(|x: Vec<u8>| x@)),
{
    let ghost v = ps@.map_values(|x: Vec<u8>| x@);
    let mut out: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    assert(v.take(0) =~= Seq::empty());
    while i < ps.len()
        invariant
            i <= ps@.len(),
            v == ps@.map_values(|x: Vec<u8>| x@),
            out@ == flat(v.take(i as int)),
        decreases ps@.len() - i,
    {
        let p = &ps[i];
        push_range(&mut out, p.as_slice(), 0, p.len());
        proof {
            assert(p@.subrange(0, p@.len() as int) =~= p@);
            assert(v.take(i + 1).drop_last() =~= v.take(i as int));
        }
        i += 1;
    }
    assert(v.take(i as int) =~= v);
    out
}

impl Wal {
    /// The log is what its part of a device in state `d` holds.
    pub closed spec fn inv(&self, d: DiskState) -> bool {
        &&& self.log.inv(d)
        &&& self.buf@ == encode(self.buffered@)
        &&& fit(self.buffered@)
        &&& !d.dead ==> {
            &&& stores(self.log@, self.synced@)
            &&& (self.log@.len() == 0) == (self.synced@.len() == 0)
            &&& self.buf@.len() > 0 ==> chunks_len(self.buf@.len()) <= self.room()
        }
    }

    pub closed spec fn part(&self) -> Part {
        self.log.part()
    }

    pub fn part_exec(&self) -> (r: Part)
        ensures
            r == self.part(),
    {
        self.log.part_exec()
    }

    pub closed spec fn view(&self) -> WalView {
        WalView { synced: self.synced@, buffered: self.buffered@ }
    }

    pub proof fn lemma_part(&self, d: DiskState)
        requires
            self.inv(d),
        ensures
            3 <= self.part().n <= u32::MAX,
    {
        self.log.lemma_part(d);
    }

    /// An empty log has room everywhere.
    pub proof fn lemma_empty_room(&self, d: DiskState)
        requires
            self.inv(d),
            !d.dead,
            self@.synced.len() == 0,
        ensures
            self.room() == blocks_of(self.part().n as int) - 1,
    {
    }

    pub proof fn lemma_room(&self, d: DiskState)
        requires
            self.inv(d),
            !d.dead,
        ensures
            self.room() <= blocks_of(self.part().n as int) - 1,
    {
    }

    /// Of a log on a dead device nothing is claimed.
    pub proof fn lemma_dead(&self, a: DiskState, b: DiskState)
        requires
            self.inv(a),
            b.dead,
        ensures
            self.inv(b),
    {
        self.log.lemma_dead(a, b);
    }

    /// The generation of the log, if it holds something.
    pub closed spec fn gen(&self) -> u32 {
        gen_of(self.log@[0])
    }

    /// Blocks not yet used by synced records.
    pub closed spec fn room(&self) -> int {
        self.log.room()
    }

    pub fn free(&self) -> (r: u64)
        requires
            exists|d: DiskState| #[trigger] self.inv(d),
        ensures
            r == self.room(),
    {
        proof {
            let d = choose|d: DiskState| #[trigger] self.inv(d);
            assert(self.log.inv(d));
        }
        self.log.room_exec()
    }

    /// What is done elsewhere on the device does not touch the log.
    pub proof fn lemma_calm(&self, a: DiskState, b: DiskState)
        requires
            self.inv(a),
            !a.dead,
            b.dead || self.part().calm(a, b),
        ensures
            self.inv(b),
    {
        self.log.lemma_calm(a, b);
    }

    /// A record of `n` bytes can be appended.
    pub open spec fn fits(&self, n: nat) -> bool {
        &&& n <= u32::MAX
        &&& encode(self@.buffered).len() + 4 + n + DATA <= usize::MAX
        &&& chunks_len(encode(self@.buffered).len() + 4 + n) <= self.room()
    }

    /// All records, synced and buffered, fit in the blocks of the log.
    pub proof fn lemma_size(&self, d: DiskState)
        requires
            self.inv(d),
            !d.dead,
        ensures
            encode(self@.synced + self@.buffered).len() == encode(self@.synced).len() + encode(self@.buffered).len(),
            encode(self@.synced + self@.buffered).len() <= DATA * (blocks_of(self.part().n as int) - 1),
    {
        self.log.lemma_sizes(d);
        lemma_flat_len(self.log@);
        lemma_encode_add(self.synced@, self.buffered@);
        let (n, a, r) = (self.buf@.len() as int, self.log@.len() as int, self.room());
        assert(r == blocks_of(self.part().n as int) - 1 - a);
        if n > 0 {
            assert(n <= 4076 * r) by (nonlinear_arith)
                requires
                    (n + 4075) / 4076 <= r,
            ;
        }
        assert(4076 * a + 4076 * r == 4076 * (a + r)) by (nonlinear_arith);
    }

    /// Between operations a crash loses the buffered records and nothing else.
    pub proof fn lemma_quiet(&self, d: DiskState)
        requires
            self.inv(d),
            !d.dead,
        ensures
            self.part().ready(d),
            forall|img: Image| #[trigger] self.part().on(d).crash_image(img) ==> wal_yields(img, self@.synced, self@.synced),
            forall|img: Image| #[trigger]
                self.part().on(d).crash_image(img) ==> if self@.synced.len() == 0 {
                    off_at(img, 0)
                } else {
                    on_at(img, 0) && gen_in(img) == self.gen()
                },
            forall|img: Image| #[trigger] self.part().on(d).crash_image(img) ==> full(img),
    {
        self.log.lemma_quiet(d);
        assert forall|img: Image| #[trigger] self.part().on(d).crash_image(img) implies if self@.synced.len() == 0 {
            off_at(img, 0)
        } else {
            on_at(img, 0) && gen_in(img) == self.gen()
        } by {
            lemma_clean(self.part().on(d), self.log@, img);
        }
        assert forall|img: Image| #[trigger] self.part().on(d).crash_image(img) implies full(img) by {
            assert(yields(img, self.log@, self.log@));
            assert forall|ps: Seq<Seq<u8>>| #[trigger] holds(img, ps) && ps.len() > 0 implies tells(ps) by {
                assert(stores(ps, self.synced@));
            }
        }
        assert forall|img: Image| #[trigger] self.part().on(d).crash_image(img) implies wal_yields(
            img,
            self@.synced,
            self@.synced,
        ) by {
            lemma_yields(img, self.log@, self.log@, self.synced@, self.synced@);
        }
    }

    /// The block whose flag let in the last records.
    pub closed spec fn hinge(&self) -> int {
        self.log.hinge()
    }

    /// `x` differs from the log's block of that number at most in the flag.
    pub closed spec fn unflagged(&self, x: Seq<u8>) -> bool {
        has_page(place(self.log@, self.hinge()), x, page_at(self.log@, self.hinge()))
    }

    /// If the last write of that block was lost, recovery nevertheless finds every record (`Log::lemma_lost`).
    pub proof fn lemma_lost(&self, d: DiskState, img: Image, x: Seq<u8>)
        requires
            self.inv(d),
            !d.dead,
            self@.synced.len() > 0,
            self.part().on(d).crash_image(img),
            self.unflagged(x),
        ensures
            0 <= self.hinge() < self.part().n,
            recovers(img.update(self.hinge(), x), self@.synced),
            wal_turns(img.update(self.hinge(), x), self@.synced, self@.synced, self.gen()),
    {
        self.log.lemma_lost(d, img, x);
        let j = img.update(self.hinge(), x);
        lemma_begins(j, self.log@);
        assert forall|ps: Seq<Seq<u8>>| #[trigger] holds(j, ps) && ps.len() > 0 implies tells(ps) by {
            assert(stores(ps, self.synced@));
        }
        lemma_yields(img.update(self.hinge(), x), self.log@, self.log@, self.synced@, self.synced@);
    }

    /// Makes the part an empty log. A crash before it returns can leave the log that was there; if there was none, no log at all.
    pub fn create<D: Disk>(part: Part, dev: &mut D) -> (r: Result<Wal, IoError>)
        requires
            part.ready(old(dev)@),
            3 <= part.n <= u32::MAX,
        ensures
            part.steps(old(dev)@, final(dev)@, any()),
            sure(part.on(old(dev)@)) ==> part.steps(old(dev)@, final(dev)@, wanes(part.on(old(dev)@))),
            calls(old(dev)@, final(dev)@) <= 3,
            final(dev)@.dead == (r is Err),
            r matches Ok(w) ==> {
                &&& w.inv(final(dev)@)
                &&& w.part() == part
                &&& w@.synced.len() == 0
                &&& w@.buffered.len() == 0
                &&& w.room() == blocks_of(part.n as int) - 1
            },
            r is Err ==> old(dev)@.faulty,
    {
        match Log::create(part, dev) {
            Ok(log) => Ok(Wal { log, buf: Vec::new(), synced: Ghost(Seq::empty()), buffered: Ghost(Seq::empty()) }),
            Err(e) => Err(e),
        }
    }

    /// Whether every record is durable.
    pub fn idle(&self) -> (r: bool)
        requires
            exists|d: DiskState| #[trigger] self.inv(d),
        ensures
            r == (self@.buffered.len() == 0),
    {
        proof {
            if self.buffered@.len() > 0 {
                lemma_encode_front(self.buffered@);
            }
        }
        self.buf.len() == 0
    }

    /// Adds a record to the next batch. Nothing reaches the device.
    pub fn append(&mut self, rec: &[u8]) -> (r: Result<(), WalError>)
        requires
            exists|d: DiskState| #[trigger] old(self).inv(d) && !d.dead,
        ensures
            forall|d: DiskState| #[trigger] old(self).inv(d) ==> final(self).inv(d),
            final(self).part() == old(self).part(),
            final(self).room() == old(self).room(),
            final(self)@.synced == old(self)@.synced,
            r is Ok ==> final(self)@.buffered == old(self)@.buffered.push(rec@),
            r is Ok ==> chunks_len(encode(final(self)@.buffered).len()) <= old(self).room(),
            final(self).gen() == old(self).gen(),
            r is Err ==> final(self)@.buffered == old(self)@.buffered,
            r matches Err(e) ==> e is Full && !old(self).fits(rec@.len()),
    {
        let ghost d = choose|d: DiskState| #[trigger] self.inv(d) && !d.dead;
        assert(self.log.inv(d));
        let n = rec.len();
        if n > u32::MAX as usize || n > usize::MAX - 4 - DATA || self.buf.len() > usize::MAX - 4 - DATA - n {
            return Err(WalError::Full);
        }
        let total = self.buf.len() + 4 + n;
        if ((total + DATA - 1) / DATA) as u64 > self.log.room_exec() {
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

    /// Drops the records not yet synced.
    pub fn forget(&mut self)
        ensures
            forall|d: DiskState| #[trigger] old(self).inv(d) ==> final(self).inv(d),
            final(self).part() == old(self).part(),
            final(self).room() == old(self).room(),
            final(self)@.synced == old(self)@.synced,
            final(self)@.buffered.len() == 0,
            final(self).gen() == old(self).gen(),
    {
        self.buf = Vec::new();
        self.buffered = Ghost(Seq::empty());
        assert(self.buf@ =~= encode(self.buffered@));
    }

    /// The generation of the log after a `sync`: as it is, or what the first record says (`lemma_next_gen`).
    pub closed spec fn next_gen(&self) -> u32 {
        if self.log@.len() > 0 {
            self.gen()
        } else {
            gen_of(chunks(encode(self@.buffered))[0])
        }
    }

    pub proof fn lemma_next_gen(&self, d: DiskState)
        requires
            self.inv(d),
            !d.dead,
        ensures
            self@.synced.len() > 0 ==> self.next_gen() == self.gen(),
            self@.synced.len() == 0 && self@.buffered.len() > 0 && self@.buffered[0].len() >= 4 ==> self.next_gen() == gen_rec(
                self@.buffered,
            ),
    {
        if self@.synced.len() == 0 && self@.buffered.len() > 0 && self@.buffered[0].len() >= 4 {
            lemma_gen_rec(self@.buffered);
        }
    }

    /// Makes every buffered record durable, all at once.
    pub fn sync<D: Disk>(&mut self, dev: &mut D) -> (r: Result<(), IoError>)
        requires
            old(self).inv(old(dev)@),
            !old(dev)@.dead,
        ensures
            final(self).inv(final(dev)@),
            final(self).part() == old(self).part(),
            final(dev)@.dead == (r is Err),
            calls(old(dev)@, final(dev)@) <= chunks_len(encode(old(self)@.buffered).len()) + 4 + if old(self)@.synced.len() == 0 {
                old(self).part().n / 1361 + 1
            } else {
                0
            },
            r is Ok ==> final(self)@.synced == old(self)@.synced + old(self)@.buffered && final(self)@.buffered.len() == 0,
            r is Ok && old(self)@.buffered.len() > 0 ==> final(self).room() == old(self).room() - chunks_len(
                encode(old(self)@.buffered).len(),
            ),
            r is Err ==> old(dev)@.faulty,
            old(self).part().steps(
                old(dev)@,
                final(dev)@,
                |img: Image| wal_turns(img, old(self)@.synced, old(self)@.synced + old(self)@.buffered, old(self).next_gen()),
            ),
            r is Ok && final(self)@.synced.len() > 0 ==> final(self).gen() == old(self).next_gen(),
    {
        let ghost part = self.part();
        let ghost d0 = dev@;
        let ghost a = self.synced@;
        let ghost b = a + self.buffered@;
        let ghost g = self.next_gen();
        let ghost q = |img: Image| wal_turns(img, a, b, g);
        proof {
            self.log.lemma_quiet(d0);
            part.lemma_steps_refl(d0, q);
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
        let ghost pa = self.log@;
        let ghost pb = pa + chunks(self.buf@);
        proof {
            lemma_chunks_len(self.buf@);
            lemma_flat_chunks(self.buf@);
            lemma_flat_add(pa, chunks(self.buf@));
            lemma_encode_add(a, self.buffered@);
            assert(stores(pb, b));
            assert(self.buffered@.len() > 0);
            assert(chunks(self.buf@).len() > 0);
            assert(pb[0] == if pa.len() > 0 { pa[0] } else { chunks(self.buf@)[0] });
        }
        let r = self.log.append(dev, self.buf.as_slice());
        proof {
            let y = |img: Image| yields(img, pa, pb);
            assert forall|img: Image| #[trigger] y(img) implies q(img) by {
                lemma_turns(img, pa, pb, a, b, g);
            }
            part.lemma_steps_weaken(d0, dev@, y, q);
        }
        if r.is_ok() {
            self.buf = Vec::new();
            self.synced = Ghost(b);
            self.buffered = Ghost(Seq::empty());
        }
        r
    }
}

} // verus!
