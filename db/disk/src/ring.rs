//! A write-ahead log that makes a commit durable with one flush, on the premises of `disk` alone: it trusts no checksum. Its calls are those of
//! `journal::Journal`, and so is what they ensure, but for one thing, below.
//!
//! A commit is written behind the last one in a ring, in blocks each of whose bytes says that it is new (`mark`), and flushed. After a crash the log
//! goes on while its blocks landed whole, and ends with the last that ends a commit. That needs every block ahead to be wholly of the other phase,
//! durably. In a ring it is, when the ring comes round again; `open` sees to it for those that a crash may have left half written.
//!
//! `turn` writes the new log behind the old one, says where it starts in the slot not in use, flushes, and then changes which slot counts. A log takes
//! at most half of the ring, so there is always room.
//!
//! *What a `Journal` promises and this does not:* if the device loses the write of the last commit and says nothing, the log is as a crash before that write
//! leaves it, and `open` finds the log without that commit and cannot tell (`Journal::lemma_lost` has nothing like it here). With one flush nothing could.
//! A write lost within the log ends the log there, as silently; one that leaves a block of an older log with the same phase is refused, since every
//! block has its place and its log's generation in it. If the last write of a `turn` is lost, the one that says which slot counts, `open` finds the log from before
//! that turn, if nothing has been written over it. If the write of the slot itself is, it still says where the log began that it named last: the one before that,
//! if that is there, or none, and then it is refused.
use crate::crc::*;
#[allow(unused_imports)]
use crate::disk::*;
use crate::journal::*;
use crate::lane::*;
use crate::mark::*;
use crate::part::*;
use crate::wal::*;
use vstd::prelude::*;

verus! {

// --- the log on a device ---

/// Block `b` holds `y`, and a flush makes that durable.
spec fn placed(m: Media, b: int, y: Seq<u8>) -> bool {
    m.cur[b] == y && !m.loose[b]
}

/// Slot `v` counts and names `h`, durably.
spec fn seated(m: Media, v: bool, h: Head) -> bool {
    &&& fixed(m.may[0], choice(v))
    &&& fixed(m.may[slot_at(v)], slot(h))
}

/// `n` blocks, and a log that starts in the ring.
spec fn fits_in(m: Media, h: Head) -> bool {
    &&& wide(m.may.len() as int)
    &&& m.cur.len() == m.may.len()
    &&& h.q.p < ring_of(m.may.len() as int)
}

/// The log `cs`, of which `e` blocks are durable and the others may be on their way; what is ahead can be written.
spec fn grows(m: Media, h: Head, cs: Seq<Blk>, e: int) -> bool {
    &&& fits_in(m, h)
    &&& 0 <= e <= cs.len()
    &&& lies(m, h, cs, e)
    &&& fresh(m, h, cs.len() as int)
}

/// Blocks `from .. to` of the log were written.
spec fn sent(m: Media, h: Head, cs: Seq<Blk>, from: int, to: int) -> bool {
    forall|j: int| from <= j < to ==> placed(m, FRONT + place(m, h, j).p, made(m, h, j, #[trigger] cs[j]))
}

/// The log at rest.
spec fn rests(m: Media, v: bool, h: Head, cs: Seq<Blk>, rs: Records) -> bool {
    &&& seated(m, v, h)
    &&& grows(m, h, cs, cs.len() as int)
    &&& batch(cs, cs.len() as int, rs, rs)
}

/// What a write does to the block written.
proof fn lemma_put(m: Media, b: int, c: Seq<u8>, t: bool, y: Seq<u8>)
    requires
        0 <= b < m.may.len(),
        m.cur.len() == m.may.len(),
        m.loose.len() == m.may.len(),
    ensures
        placed(m.write(b, y), b, y),
        y == enc(c, t) && tame(m.may[b], c, t) ==> tame(m.write(b, y).may[b], c, t),
        aged(y, t) && stale(m.may[b], t) ==> stale(m.write(b, y).may[b], t),
{
    reveal(tame);
    reveal(stale);
    let now = m.write(b, y).may[b];
    assert forall|i: int, x: u8| 0 <= i < BLOCK && #[trigger] now[i].contains(x) implies m.may[b][i].contains(x) || x == y[i] by {
        assert(now[i] == m.may[b][i].insert(y[i]));
    }
    if aged(y, t) && stale(m.may[b], t) {
        assert forall|i: int, x: u8| 0 <= i < BLOCK && #[trigger] now[i].contains(x) implies !marked(x, t) by {
            assert(!marked(y[i], t));
        }
    }
}

proof fn lemma_flush_fewer(m: Media, b: int)
    requires
        m.wf(),
        0 <= b < m.may.len(),
    ensures
        forall|y: Seq<u8>| #[trigger] fixed(m.may[b], y) ==> fixed(m.flushed().may[b], y),
        forall|c: Seq<u8>, t: bool| #[trigger] tame(m.may[b], c, t) ==> tame(m.flushed().may[b], c, t),
        forall|t: bool| #[trigger] stale(m.may[b], t) ==> stale(m.flushed().may[b], t),
{
    let f = m.flushed();
    assert forall|i: int, x: u8| 0 <= i < BLOCK && #[trigger] f.may[b][i].contains(x) implies m.may[b][i].contains(x) by {
        assert(m.may[b][i].contains(m.cur[b][i]));
    }
    lemma_fewer(m.may[b], f.may[b]);
}

/// What a flush does.
proof fn lemma_settled(m: Media)
    requires
        m.wf(),
    ensures
        m.flushed().wf(),
        forall|b: int, y: Seq<u8>| 0 <= b < m.may.len() && #[trigger] placed(m, b, y) ==> fixed(m.flushed().may[b], y),
        forall|b: int, y: Seq<u8>| 0 <= b < m.may.len() && #[trigger] fixed(m.may[b], y) ==> fixed(m.flushed().may[b], y),
        forall|b: int, c: Seq<u8>, t: bool| 0 <= b < m.may.len() && #[trigger] tame(m.may[b], c, t) ==> tame(m.flushed().may[b], c, t),
        forall|b: int, t: bool| 0 <= b < m.may.len() && #[trigger] stale(m.may[b], t) ==> stale(m.flushed().may[b], t),
{
    lemma_flushed(m);
    let f = m.flushed();
    assert forall|b: int, y: Seq<u8>| 0 <= b < m.may.len() && #[trigger] placed(m, b, y) implies fixed(f.may[b], y) by {
        reveal(fixed);
        assert(m.cur[b].len() == BLOCK);
        assert forall|i: int, x: u8| 0 <= i < BLOCK && #[trigger] f.may[b][i].contains(x) implies x == y[i] by {
            assert(f.may[b][i] == set![m.cur[b][i]]);
        }
    }
    assert forall|b: int, y: Seq<u8>| 0 <= b < m.may.len() && #[trigger] fixed(m.may[b], y) implies fixed(f.may[b], y) by {
        lemma_flush_fewer(m, b);
    }
    assert forall|b: int, c: Seq<u8>, t: bool| 0 <= b < m.may.len() && #[trigger] tame(m.may[b], c, t) implies tame(f.may[b], c, t) by {
        lemma_flush_fewer(m, b);
    }
    assert forall|b: int, t: bool| 0 <= b < m.may.len() && #[trigger] stale(m.may[b], t) implies stale(f.may[b], t) by {
        lemma_flush_fewer(m, b);
    }
}

/// A block of the log is written.
proof fn lemma_grow_write(m: Media, h: Head, cs: Seq<Blk>, e: int, i: int, y: Seq<u8>)
    requires
        m.wf(),
        grows(m, h, cs, e),
        sent(m, h, cs, e, i),
        e <= i < cs.len(),
        y == made(m, h, i, cs[i]),
    ensures
        0 <= FRONT + place(m, h, i).p < m.may.len(),
        grows(m.write(FRONT + place(m, h, i).p, y), h, cs, e),
        sent(m.write(FRONT + place(m, h, i).p, y), h, cs, e, i + 1),
{
    let n = ring_of(m.may.len() as int);
    let b = FRONT + place(m, h, i).p;
    let w = m.write(b, y);
    lemma_spot(h.q, i, n);
    lemma_put(m, b, text(place(m, h, i).p as int, h.g, cs[i]), place(m, h, i).t, y);
    assert(w.may.len() == m.may.len());
    assert(tame(may_at(m, h, i), text(place(m, h, i).p as int, h.g, cs[i]), place(m, h, i).t));
    assert forall|j: int| 0 <= j < n && j != i implies #[trigger] may_at(w, h, j) == may_at(m, h, j) by {
        assert(h.q.go(j, n).p != h.q.go(i, n).p);
    }
    assert forall|j: int| 0 <= j < e implies fixed(may_at(w, h, j), made(w, h, j, #[trigger] cs[j])) by {
        assert(may_at(w, h, j) == may_at(m, h, j));
        assert(made(w, h, j, cs[j]) == made(m, h, j, cs[j]));
    }
    assert forall|j: int| e <= j < cs.len() implies tame(may_at(w, h, j), text(place(w, h, j).p as int, h.g, #[trigger] cs[j]), place(w, h, j).t) by {
        assert(tame(may_at(m, h, j), text(place(m, h, j).p as int, h.g, cs[j]), place(m, h, j).t));
        if j != i {
            assert(may_at(w, h, j) == may_at(m, h, j));
        }
    }
    assert forall|j: int| cs.len() <= j < n implies stale(#[trigger] may_at(w, h, j), place(w, h, j).t) by {
        assert(may_at(w, h, j) == may_at(m, h, j));
    }
    assert forall|j: int| e <= j < i + 1 implies placed(w, FRONT + place(w, h, j).p, made(w, h, j, #[trigger] cs[j])) by {
        if j != i {
            assert(placed(m, FRONT + place(m, h, j).p, made(m, h, j, cs[j])));
            assert(h.q.go(j, n).p != h.q.go(i, n).p);
        }
    }
}

/// And all of them are flushed.
proof fn lemma_grow_flush(m: Media, h: Head, cs: Seq<Blk>, e: int)
    requires
        m.wf(),
        grows(m, h, cs, e),
        sent(m, h, cs, e, cs.len() as int),
    ensures
        grows(m.flushed(), h, cs, cs.len() as int),
{
    let n = ring_of(m.may.len() as int);
    let f = m.flushed();
    lemma_settled(m);
    assert(f.may.len() == m.may.len());
    assert forall|j: int| 0 <= j < n implies 0 <= FRONT + #[trigger] place(m, h, j).p < m.may.len() by {
        lemma_spot(h.q, j, n);
    }
    assert forall|j: int| 0 <= j < cs.len() implies fixed(may_at(f, h, j), made(f, h, j, #[trigger] cs[j])) by {
        assert(0 <= FRONT + place(m, h, j).p < m.may.len());
        if j < e {
            assert(fixed(may_at(m, h, j), made(m, h, j, cs[j])));
        } else {
            assert(placed(m, FRONT + place(m, h, j).p, made(m, h, j, cs[j])));
        }
    }
    assert forall|j: int| cs.len() <= j < n implies stale(#[trigger] may_at(f, h, j), place(f, h, j).t) by {
        assert(0 <= FRONT + place(m, h, j).p < m.may.len());
        assert(stale(may_at(m, h, j), place(m, h, j).t));
    }
}

/// Which log an image has, if that is settled.
proof fn lemma_seated(m: Media, v: bool, h: Head, img: Image)
    requires
        fits_in(m, h),
        seated(m, v, h),
        m.crash_image(img),
    ensures
        elects(img[0]),
        starts_at(img, v, h),
        forall|w: bool| #[trigger] names(img[0], w) ==> w == v,
        forall|k: Head| #[trigger] starts_at(img, v, k) ==> k == h,
        sound(img, h) ==> ring_good(img),
        forall|rs: Records| #[trigger] ring_reads(img, rs) ==> finds(img, h, rs),
{
    assert(block_image(m.may[0], img[0]));
    lemma_fixed(m.may[0], choice(v), img[0]);
    assert(block_image(m.may[slot_at(v)], img[slot_at(v)]));
    lemma_fixed(m.may[slot_at(v)], slot(h), img[slot_at(v)]);
    assert forall|k: Head| #[trigger] starts_at(img, v, k) implies k == h by {
        lemma_slot_inj(k, h);
    }
}

/// While a commit is under way.
proof fn lemma_grow_image(m: Media, v: bool, h: Head, cs: Seq<Blk>, e: int, a: Records, b: Records, img: Image)
    requires
        seated(m, v, h),
        grows(m, h, cs, e),
        batch(cs, e, a, b),
        m.crash_image(img),
    ensures
        ring_yields(img, a, b),
{
    lemma_open_end(m, h, cs.len() as int);
    lemma_batch(m, h, cs, e, a, b, img);
    lemma_seated(m, v, h, img);
}

/// At rest a crash leaves the records.
proof fn lemma_rest_image(m: Media, v: bool, h: Head, cs: Seq<Blk>, rs: Records)
    requires
        rests(m, v, h, cs, rs),
    ensures
        forall|img: Image| #[trigger] m.crash_image(img) ==> ring_yields(img, rs, rs),
{
    assert forall|img: Image| #[trigger] m.crash_image(img) implies ring_yields(img, rs, rs) by {
        lemma_grow_image(m, v, h, cs, cs.len() as int, rs, rs, img);
    }
}

/// And they are among what recovery may yield.
proof fn lemma_rest_could(m: Media, v: bool, h: Head, cs: Seq<Blk>, rs: Records)
    requires
        m.wf(),
        rests(m, v, h, cs, rs),
    ensures
        ring_could(m, rs),
{
    lemma_rest_image(m, v, h, cs, rs);
    lemma_cur_image(m);
    let r = lemma_ring_reads(m.cur);
}

/// Work on blocks of which every crash leaves less than before.
proof fn lemma_rest_tamer(a: Media, b: Media, v: bool, h: Head, cs: Seq<Blk>, rs: Records)
    requires
        a.wf(),
        b.wf(),
        a.may.len() == b.may.len(),
        forall|x: int, i: int, y: u8| 0 <= x < a.may.len() && 0 <= i < BLOCK && #[trigger] b.may[x][i].contains(y) ==> a.may[x][i].contains(y),
    ensures
        rests(a, v, h, cs, rs) ==> rests(b, v, h, cs, rs),
        fits_in(a, h) && fresh(a, h, 0) ==> fits_in(b, h) && fresh(b, h, 0),
{
    let n = ring_of(a.may.len() as int);
    assert forall|x: int| 0 <= x < a.may.len() implies {
        &&& forall|y: Seq<u8>| #[trigger] fixed(a.may[x], y) ==> fixed(b.may[x], y)
        &&& forall|t: bool| #[trigger] stale(#[trigger] a.may[x], t) ==> stale(b.may[x], t)
    } by {
        lemma_fewer(a.may[x], b.may[x]);
    }
    if fits_in(a, h) {
        assert forall|j: int| 0 <= j < n implies 0 <= FRONT + #[trigger] place(a, h, j).p < a.may.len() by {
            lemma_spot(h.q, j, n);
        }
        assert forall|j: int| 0 <= j < n && stale(may_at(a, h, j), place(a, h, j).t) implies stale(#[trigger] may_at(b, h, j), place(b, h, j).t) by {
            assert(0 <= FRONT + place(a, h, j).p < a.may.len());
        }
        if fresh(a, h, 0) {
            assert forall|j: int| 0 <= j < n implies stale(#[trigger] may_at(b, h, j), place(b, h, j).t) by {
                assert(stale(may_at(a, h, j), place(a, h, j).t));
            }
        }
        if rests(a, v, h, cs, rs) {
            assert forall|j: int| 0 <= j < cs.len() implies fixed(may_at(b, h, j), made(b, h, j, #[trigger] cs[j])) by {
                assert(0 <= FRONT + place(a, h, j).p < a.may.len());
                assert(fixed(may_at(a, h, j), made(a, h, j, cs[j])));
            }
            assert forall|j: int| cs.len() <= j < n implies stale(#[trigger] may_at(b, h, j), place(b, h, j).t) by {
                assert(stale(may_at(a, h, j), place(a, h, j).t));
            }
        }
    }
}

// --- the proofs about `turn` ---

/// The log that follows `h`, which has `e` blocks.
spec fn after_log(m: Media, h: Head, e: int) -> Head {
    Head { q: h.q.go(e, ring_of(m.may.len() as int)), g: next(h.g) }
}

/// What the ring has behind a log can be written as the next one, up to all of the ring.
proof fn lemma_next_fresh(m: Media, h: Head, cs: Seq<Blk>)
    requires
        grows(m, h, cs, cs.len() as int),
    ensures
        fits_in(m, after_log(m, h, cs.len() as int)),
        fresh(m, after_log(m, h, cs.len() as int), 0),
{
    let (e, n) = (cs.len() as int, ring_of(m.may.len() as int));
    let k = after_log(m, h, e);
    lemma_spot(h.q, e, n);
    assert forall|j: int| 0 <= j < n implies stale(#[trigger] may_at(m, k, j), place(m, k, j).t) by {
        lemma_go(h.q, e, j, n);
        if e + j < n {
            assert(stale(may_at(m, h, e + j), place(m, h, e + j).t));
        } else {
            let i = e + j - n;
            assert(fixed(may_at(m, h, i), made(m, h, i, cs[i])));
            lemma_kinds(may_at(m, h, i), text(place(m, h, i).p as int, h.g, cs[i]), place(m, h, i).t);
        }
    }
}

/// A log all of whose blocks can be written lies there, as far as it landed: not at all.
proof fn lemma_begin(m: Media, h: Head, cs: Seq<Blk>)
    requires
        fits_in(m, h),
        fresh(m, h, 0),
        cs.len() <= cap_of(m.may.len() as int),
        forall|j: int| 0 <= j < cs.len() ==> (#[trigger] cs[j]).data.len() <= LOAD,
    ensures
        grows(m, h, cs, 0),
{
    assert forall|j: int| 0 <= j < cs.len() implies tame(may_at(m, h, j), text(place(m, h, j).p as int, h.g, #[trigger] cs[j]), place(m, h, j).t) by {
        assert(stale(may_at(m, h, j), place(m, h, j).t));
        lemma_kinds(may_at(m, h, j), text(place(m, h, j).p as int, h.g, cs[j]), place(m, h, j).t);
    }
}

/// More blocks behind a log at rest.
proof fn lemma_extend(m: Media, h: Head, cs: Seq<Blk>, more: Seq<Blk>)
    requires
        grows(m, h, cs, cs.len() as int),
        cs.len() + more.len() <= cap_of(m.may.len() as int),
        forall|j: int| 0 <= j < more.len() ==> (#[trigger] more[j]).data.len() <= LOAD,
    ensures
        grows(m, h, cs + more, cs.len() as int),
{
    let (e, all) = (cs.len() as int, cs + more);
    assert forall|j: int| 0 <= j < all.len() implies (#[trigger] all[j]).data.len() <= LOAD by {
        if j < e {
            assert(all[j] == cs[j]);
        } else {
            assert(all[j] == more[j - e]);
        }
    }
    assert forall|j: int| 0 <= j < e implies fixed(may_at(m, h, j), made(m, h, j, #[trigger] all[j])) by {
        assert(all[j] == cs[j]);
    }
    assert forall|j: int| e <= j < all.len() implies tame(may_at(m, h, j), text(place(m, h, j).p as int, h.g, #[trigger] all[j]), place(m, h, j).t) by {
        assert(stale(may_at(m, h, j), place(m, h, j).t));
        lemma_kinds(may_at(m, h, j), text(place(m, h, j).p as int, h.g, all[j]), place(m, h, j).t);
    }
}

/// The old log `cs` while the new one is written behind it.
spec fn old_log(m: Media, v: bool, h: Head, cs: Seq<Blk>, rs: Records) -> bool {
    &&& fits_in(m, h)
    &&& seated(m, v, h)
    &&& lies(m, h, cs, cs.len() as int)
    &&& batch(cs, cs.len() as int, rs, rs)
}

/// Writing the new one leaves it.
proof fn lemma_old_write(m: Media, v: bool, h: Head, cs: Seq<Blk>, rs: Records, b: int, y: Seq<u8>)
    requires
        old_log(m, v, h, cs, rs),
        0 < b < m.may.len(),
        b != slot_at(v),
        b == slot_at(!v) || exists|i: int| 0 <= i < cap_of(m.may.len() as int) && b == FRONT + #[trigger] place(m, after_log(m, h, cs.len() as int), i).p,
    ensures
        old_log(m.write(b, y), v, h, cs, rs),
{
    let (e, n) = (cs.len() as int, ring_of(m.may.len() as int));
    let w = m.write(b, y);
    assert(w.may.len() == m.may.len());
    assert forall|j: int| 0 <= j < e implies fixed(may_at(w, h, j), made(w, h, j, #[trigger] cs[j])) by {
        assert(fixed(may_at(m, h, j), made(m, h, j, cs[j])));
        if b != slot_at(!v) {
            let i = choose|i: int| 0 <= i < cap_of(m.may.len() as int) && b == FRONT + #[trigger] place(m, after_log(m, h, e), i).p;
            lemma_go(h.q, e, i, n);
            lemma_spot(h.q, e + i, n);
            assert(h.q.go(j, n).p != h.q.go(e + i, n).p);
        }
        assert(may_at(w, h, j) == may_at(m, h, j));
    }
}

proof fn lemma_old_flush(m: Media, v: bool, h: Head, cs: Seq<Blk>, rs: Records)
    requires
        m.wf(),
        old_log(m, v, h, cs, rs),
    ensures
        old_log(m.flushed(), v, h, cs, rs),
{
    let n = ring_of(m.may.len() as int);
    let f = m.flushed();
    lemma_settled(m);
    assert forall|j: int| 0 <= j < cs.len() implies fixed(may_at(f, h, j), made(f, h, j, #[trigger] cs[j])) by {
        lemma_spot(h.q, j, n);
        assert(fixed(may_at(m, h, j), made(m, h, j, cs[j])));
    }
}

/// Until the slot changes a crash leaves the old log.
proof fn lemma_old_image(m: Media, v: bool, h: Head, cs: Seq<Blk>, rs: Records, new: Seq<Blk>, img: Image)
    requires
        old_log(m, v, h, cs, rs),
        grows(m, after_log(m, h, cs.len() as int), new, 0),
        new.len() > 0,
        m.crash_image(img),
    ensures
        ring_yields(img, rs, rs),
{
    lemma_old_sound(m, v, h, cs, rs, new, 0, img);
    lemma_seated(m, v, h, img);
}

proof fn lemma_old_sound(m: Media, v: bool, h: Head, cs: Seq<Blk>, rs: Records, new: Seq<Blk>, i: int, img: Image)
    requires
        fits_in(m, h),
        lies(m, h, cs, cs.len() as int),
        batch(cs, cs.len() as int, rs, rs),
        grows(m, after_log(m, h, cs.len() as int), new, i),
        new.len() > 0,
        m.crash_image(img),
    ensures
        sound(img, h),
        forall|r: Records| #[trigger] finds(img, h, r) ==> r == rs,
{
    let (e, n) = (cs.len() as int, ring_of(m.may.len() as int));
    let k = after_log(m, h, e);
    lemma_go(h.q, e, 0, n);
    assert(place(m, k, 0) == place(m, h, e));
    let b = new[0];
    let c = text(place(m, h, e).p as int, next(h.g), b);
    if i > 0 {
        assert(fixed(may_at(m, k, 0), made(m, k, 0, new[0])));
        lemma_kinds(may_at(m, h, e), c, place(m, h, e).t);
    }
    assert(tame(may_at(m, h, e), c, place(m, h, e).t));
    lemma_batch(m, h, cs, e, rs, rs, img);
}

/// While the slot changes it leaves the old one or the new one.
proof fn lemma_change_image(m: Media, v: bool, h: Head, cs: Seq<Blk>, a: Records, new: Seq<Blk>, rs: Records, img: Image)
    requires
        old_log(m, v, h, cs, a),
        fixed(m.may[slot_at(!v)], slot(after_log(m, h, cs.len() as int))),
        grows(m, after_log(m, h, cs.len() as int), new, new.len() as int),
        batch(new, new.len() as int, rs, rs),
        new.len() > 0,
        m.wf(),
        m.write(0, choice(!v)).crash_image(img),
    ensures
        ring_yields(img, a, rs),
{
    let k = after_log(m, h, cs.len() as int);
    let w = m.write(0, choice(!v));
    // the rest is as at `m`
    let base = img.update(0, m.cur[0]);
    assert(m.crash_image(base)) by {
        lemma_cur_image(m);
        assert forall|b: int| 0 <= b < base.len() implies block_image(m.may[b], #[trigger] base[b]) by {
            if b != 0 {
                assert(block_image(w.may[b], img[b]));
            }
        }
    }
    lemma_old_sound(m, v, h, cs, a, new, new.len() as int, base);
    lemma_open_end(m, k, new.len() as int);
    lemma_batch(m, k, new, new.len() as int, rs, rs, base);
    lemma_same_ring(base, img, h);
    lemma_same_ring(base, img, k);
    assert(block_image(m.may[slot_at(v)], base[slot_at(v)]));
    assert(block_image(m.may[slot_at(!v)], base[slot_at(!v)]));
    lemma_fixed(m.may[slot_at(v)], slot(h), base[slot_at(v)]);
    lemma_fixed(m.may[slot_at(!v)], slot(k), base[slot_at(!v)]);
    assert(elects(img[0])) by {
        lemma_changing(m.may[0], choice(v), choice(!v), w.may[0], img[0]);
    }
    assert(starts_at(img, v, h));
    assert(starts_at(img, !v, k));
    assert forall|r: Records| #[trigger] ring_reads(img, r) implies r == a || r == rs by {
        let (u, x) = choose|u: bool, x: Head| #[trigger] names(img[0], u) && #[trigger] starts_at(img, u, x) && finds(img, x, r);
        if u == v {
            lemma_slot_inj(x, h);
            assert(finds(base, h, r) == finds(img, h, r));
        } else {
            lemma_slot_inj(x, k);
            assert(finds(base, k, r) == finds(img, k, r));
        }
    }
    assert forall|u: bool| #[trigger] names(img[0], u) implies exists|x: Head| #[trigger] starts_at(img, u, x) && sound(img, x) by {
        if u == v {
            assert(starts_at(img, u, h) && sound(img, h));
        } else {
            assert(starts_at(img, u, k) && sound(img, k));
        }
    }
}

/// Each byte of a fixed block that is written again is the old one or the new one.
proof fn lemma_changing(may: Seq<Set<u8>>, y: Seq<u8>, z: Seq<u8>, now: Seq<Set<u8>>, x: Seq<u8>)
    requires
        fixed(may, y),
        now == Seq::new(BLOCK as nat, |i: int| may[i].insert(z[i])),
        block_image(now, x),
    ensures
        forall|i: int| 0 <= i < BLOCK ==> #[trigger] x[i] == y[i] || x[i] == z[i],
{
    reveal(fixed);
    assert forall|i: int| 0 <= i < BLOCK implies #[trigger] x[i] == y[i] || x[i] == z[i] by {
        assert(now[i].contains(x[i]));
    }
}

/// What is read of a log is in the blocks of the ring.
proof fn lemma_same_ring(a: Image, b: Image, h: Head)
    requires
        wide(a.len() as int),
        a.len() == b.len(),
        h.q.p < ring_of(a.len() as int),
        forall|x: int| FRONT <= x < a.len() ==> a[x] == b[x],
    ensures
        forall|bs: Seq<Blk>| #[trigger] runs(a, h, bs) == runs(b, h, bs),
        forall|cs: Seq<Blk>| #[trigger] aims(a, h, cs) == aims(b, h, cs),
        sound(a, h) == sound(b, h),
        forall|rs: Records| #[trigger] finds(a, h, rs) == finds(b, h, rs),
{
    let n = ring_of(a.len() as int);
    assert forall|j: int| 0 <= j < n implies #[trigger] block_at(a, h, j) == block_at(b, h, j) by {
        lemma_spot(h.q, j, n);
    }
    lemma_same_blocks(a, b, h);
    lemma_same_blocks(b, a, h);
    assert forall|bs: Seq<Blk>| #[trigger] runs(a, h, bs) == runs(b, h, bs) by {
        if runs(a, h, bs) {
            assert(runs(b, h, bs));
        }
        if runs(b, h, bs) {
            assert(runs(a, h, bs));
        }
    }
    assert forall|cs: Seq<Blk>| #[trigger] aims(a, h, cs) == aims(b, h, cs) by {
        if aims(a, h, cs) {
            assert(aims(b, h, cs));
        }
        if aims(b, h, cs) {
            assert(aims(a, h, cs));
        }
    }
    if sound(a, h) {
        assert(aims(b, h, choose|cs: Seq<Blk>| aims(a, h, cs)));
        assert(sound(b, h));
    }
    if sound(b, h) {
        assert(aims(a, h, choose|cs: Seq<Blk>| aims(b, h, cs)));
        assert(sound(a, h));
    }
    assert forall|rs: Records| #[trigger] finds(a, h, rs) == finds(b, h, rs) by {
        if finds(a, h, rs) {
            let bs = choose|bs: Seq<Blk>| #[trigger] runs(a, h, bs) && stores(loads(kept(bs)), rs) && rs.len() > 0;
            assert(runs(b, h, bs));
        }
        if finds(b, h, rs) {
            let bs = choose|bs: Seq<Blk>| #[trigger] runs(b, h, bs) && stores(loads(kept(bs)), rs) && rs.len() > 0;
            assert(runs(a, h, bs));
        }
    }
}

proof fn lemma_same_blocks(a: Image, b: Image, h: Head)
    requires
        wide(a.len() as int),
        a.len() == b.len(),
        h.q.p < ring_of(a.len() as int),
        forall|j: int| 0 <= j < ring_of(a.len() as int) ==> #[trigger] block_at(a, h, j) == block_at(b, h, j),
    ensures
        forall|bs: Seq<Blk>| #[trigger] runs(a, h, bs) ==> runs(b, h, bs),
        forall|cs: Seq<Blk>| #[trigger] aims(a, h, cs) ==> aims(b, h, cs),
{
    assert forall|j: int, g: u32, x: Blk| 0 <= j < ring_of(a.len() as int) && #[trigger] seen(a, h, j, g, x) implies seen(b, h, j, g, x) by {
        reveal(seen);
        assert(block_at(a, h, j) == block_at(b, h, j));
    }
    assert forall|j: int, g: u32, x: Blk| 0 <= j < ring_of(a.len() as int) && #[trigger] meant(a, h, j, g, x) implies meant(b, h, j, g, x) by {
        reveal(meant);
        assert(block_at(a, h, j) == block_at(b, h, j));
    }
    assert forall|bs: Seq<Blk>| #[trigger] runs(a, h, bs) implies runs(b, h, bs) by {
        let j = bs.len() as int;
        assert(block_at(a, h, j) == block_at(b, h, j));
        if !torn(block_at(a, h, j), spot(a, h, j).t) {
            let x = choose|x: Blk| seen(a, h, j, next(h.g), x);
            assert(seen(b, h, j, next(h.g), x));
        }
    }
    assert forall|cs: Seq<Blk>| #[trigger] aims(a, h, cs) implies aims(b, h, cs) by {
        let j = cs.len() as int;
        let x = choose|x: Blk| meant(a, h, j, next(h.g), x);
        assert(meant(b, h, j, next(h.g), x));
    }
}

// --- the calls to the device ---

/// Writes a block; `p` holds of whatever a crash leaves from `d0` on.
fn put<D: Disk>(part: Part, dev: &mut D, b: u64, data: &Vec<u8>, Ghost(d0): Ghost<DiskState>, Ghost(p): Ghost<spec_fn(Image) -> bool>) -> (r: Result<
    (),
    IoError,
>)
    requires
        part.ready(d0),
        part.ready(old(dev)@),
        part.steps(d0, old(dev)@, p),
        b < part.n,
        data@.len() == BLOCK,
        forall|img: Image| #[trigger] part.on(old(dev)@).write(b as int, data@).crash_image(img) ==> p(img),
    ensures
        part.steps(d0, final(dev)@, p),
        final(dev)@.trace.len() == old(dev)@.trace.len() + 1,
        final(dev)@.dead == (r is Err),
        r is Err ==> d0.faulty,
        r is Ok ==> part.on(final(dev)@) == part.on(old(dev)@).write(b as int, data@) && part.ready(final(dev)@),
{
    let ghost d1 = dev@;
    let r = part.write(dev, b, data.as_slice());
    proof {
        let w = part.on(d1).write(b as int, data@);
        assert forall|img: Image| #[trigger] part.on(dev@).crash_image(img) implies p(img) by {
            assert(w.crash_image(img));
        }
        part.lemma_steps_one(d1, dev@, p);
        part.lemma_steps_trans(d0, d1, dev@, p);
    }
    r
}

/// The same for a flush.
fn settle<D: Disk>(part: Part, dev: &mut D, Ghost(d0): Ghost<DiskState>, Ghost(p): Ghost<spec_fn(Image) -> bool>) -> (r: Result<(), IoError>)
    requires
        part.ready(d0),
        part.ready(old(dev)@),
        part.steps(d0, old(dev)@, p),
        forall|img: Image| #[trigger] part.on(old(dev)@).crash_image(img) ==> p(img),
    ensures
        part.steps(d0, final(dev)@, p),
        final(dev)@.trace.len() == old(dev)@.trace.len() + 1,
        final(dev)@.dead == (r is Err),
        r is Err ==> d0.faulty,
        r is Ok ==> part.on(final(dev)@) == part.on(old(dev)@).flushed() && part.ready(final(dev)@),
        r is Ok ==> forall|img: Image| #[trigger] part.on(final(dev)@).crash_image(img) ==> p(img),
{
    let ghost d1 = dev@;
    let r = part.flush(dev);
    proof {
        let m = part.on(d1);
        part.lemma_wf(d1);
        assert forall|img: Image| #[trigger] part.on(dev@).crash_image(img) implies p(img) by {
            if r is Ok {
                lemma_flushed_image(m, img);
            }
            assert(m.crash_image(img));
        }
        part.lemma_steps_one(d1, dev@, p);
        part.lemma_steps_trans(d0, d1, dev@, p);
    }
    r
}

/// The block at `q` with bytes `from .. to` of `d`.
fn make(q: Spot, g: u32, d: &[u8], from: usize, to: usize, last: bool) -> (y: Vec<u8>)
    requires
        from <= to <= d@.len(),
        to - from <= LOAD,
        q.p <= u32::MAX,
    ensures
        y@ == enc(text(q.p as int, g, Blk { data: d@.subrange(from as int, to as int), last }), q.t),
        y@.len() == BLOCK,
{
    let ghost b = Blk { data: d@.subrange(from as int, to as int), last };
    let mut c: Vec<u8> = Vec::with_capacity(TEXT);
    push_le32(&mut c, q.p as u32);
    push_le32(&mut c, g);
    push_le32(&mut c, 2 * (to - from) as u32 + if last { 1 } else { 0 });
    push_range(&mut c, d, from, to);
    let ghost front = c@;
    proof {
        lemma_text(q.p as int, g, b);
    }
    while c.len() < TEXT
        invariant
            c@.len() <= TEXT,
            c@.len() >= front.len(),
            c@ =~= front + Seq::new((c@.len() - front.len()) as nat, |i: int| 0u8),
        decreases TEXT - c@.len(),
    {
        c.push(0);
    }
    assert(c@ =~= text(q.p as int, g, b));
    encode_block(c.as_slice(), q.t)
}

/// A block none of whose bytes has phase `t`.
fn blank(t: bool) -> (y: Vec<u8>)
    ensures
        aged(y@, t),
        y@.len() == BLOCK,
{
    let b: u8 = if t { 0 } else { 128 };
    let mut y: Vec<u8> = Vec::with_capacity(BLOCK);
    while y.len() < BLOCK
        invariant
            y@.len() <= BLOCK,
            !marked(b, t),
            forall|i: int| 0 <= i < y@.len() ==> #[trigger] y@[i] == b,
        decreases BLOCK - y@.len(),
    {
        y.push(b);
    }
    y
}

fn code_exec(v: bool) -> (c: u8)
    ensures
        c == code(v),
{
    if v {
        0xaa
    } else {
        0x55
    }
}

fn make_choice(v: bool) -> (y: Vec<u8>)
    ensures
        y@ == choice(v),
        y@.len() == BLOCK,
{
    let mut y: Vec<u8> = Vec::with_capacity(BLOCK);
    let c = code_exec(v);
    let mut i: usize = 0;
    while i < BLOCK
        invariant
            i <= BLOCK,
            c == code(v),
            y@.len() == i,
            forall|j: int| 0 <= j < i ==> #[trigger] y@[j] == choice(v)[j],
        decreases BLOCK - i,
    {
        y.push(if i == 0 || i == 8 || i == 16 { c } else { 0 });
        i += 1;
    }
    assert(y@ =~= choice(v));
    y
}

fn make_slot(h: Head) -> (y: Vec<u8>)
    requires
        h.q.p <= u32::MAX,
    ensures
        y@ == slot(h),
        y@.len() == BLOCK,
{
    let mut s: Vec<u8> = Vec::new();
    s.push(118);
    s.push(100);
    s.push(98);
    s.push(114);
    s.push(105);
    s.push(110);
    s.push(103);
    s.push(49);
    s.push(if h.q.t { 1 } else { 0 });
    assert(s@ =~= sign(h.q.t));
    assert(s@.subrange(0, 9) =~= s@);
    make(Spot { p: h.q.p, t: false }, h.g, s.as_slice(), 0, 9, true)
}

fn go_exec(q: Spot, j: u64, n: u64) -> (r: Spot)
    requires
        q.p < n,
        j < n,
        3 <= n <= u32::MAX,
    ensures
        r == q.go(j as int, n as int),
        r.p < n,
{
    if q.p + j < n {
        Spot { p: q.p + j, t: q.t }
    } else {
        Spot { p: q.p + j - n, t: !q.t }
    }
}

fn blocks_exec(n: usize) -> (r: u64)
    requires
        n + LOAD <= usize::MAX,
    ensures
        r == blocks_for(n as nat),
{
    if n == 0 {
        1
    } else {
        ((n + LOAD - 1) / LOAD) as u64
    }
}

fn slot_exec(v: bool) -> (b: u64)
    ensures
        b == slot_at(v),
{
    if v {
        2
    } else {
        1
    }
}

/// The bytes `d` are the end of the log `cs`, from block `e` on.
spec fn sending(cs: Seq<Blk>, e: int, d: Seq<u8>) -> bool {
    &&& cs.len() == e + blocks_for(d.len())
    &&& forall|i: int| 0 <= i < blocks_for(d.len()) ==> #[trigger] cs[e + i] == piece(d, i)
}

/// Writes the bytes `d` as blocks `e ..` of the log at `h`. `ok` holds of the device meanwhile, and gives `p` of what a crash leaves.
fn send<D: Disk>(
    part: Part,
    dev: &mut D,
    h: Head,
    d: &Vec<u8>,
    e: u64,
    Ghost(cs): Ghost<Seq<Blk>>,
    Ghost(ok): Ghost<spec_fn(Media) -> bool>,
    Ghost(d0): Ghost<DiskState>,
    Ghost(p): Ghost<spec_fn(Image) -> bool>,
) -> (r: Result<(), IoError>)
    requires
        part.ready(d0),
        part.ready(old(dev)@),
        part.steps(d0, old(dev)@, p),
        grows(part.on(old(dev)@), h, cs, e as int),
        sending(cs, e as int, d@),
        d@.len() + LOAD <= usize::MAX,
        ok(part.on(old(dev)@)),
        forall|m: Media, i: int, y: Seq<u8>|
            #![trigger m.write(FRONT + place(m, h, i).p, y)]
            m.may.len() == part.n && ok(m) && e <= i < cs.len() ==> ok(m.write(FRONT + place(m, h, i).p, y)),
        forall|m: Media, img: Image| #[trigger] ok(m) && m.may.len() == part.n && grows(m, h, cs, e as int) && #[trigger] m.crash_image(img) ==> p(img),
    ensures
        part.steps(d0, final(dev)@, p),
        final(dev)@.dead == (r is Err),
        r is Err ==> d0.faulty,
        final(dev)@.trace.len() <= old(dev)@.trace.len() + blocks_for(d@.len()),
        r is Ok ==> {
            let m = part.on(final(dev)@);
            &&& part.ready(final(dev)@)
            &&& final(dev)@.trace.len() == old(dev)@.trace.len() + blocks_for(d@.len())
            &&& grows(m, h, cs, e as int)
            &&& sent(m, h, cs, e as int, cs.len() as int)
            &&& ok(m)
        },
{
    let k = blocks_exec(d.len());
    let n = part.n - FRONT;
    let ghost t0 = dev@.trace.len();
    proof {
        part.lemma_wf(dev@);
    }
    let mut i: u64 = 0;
    while i < k
        invariant
            i <= k,
            k == blocks_for(d@.len()),
            n == part.n - FRONT,
            part.n >= 6,
            part.n <= u32::MAX,
            part.ready(d0),
            part.ready(dev@),
            part.steps(d0, dev@, p),
            part.on(dev@).may.len() == part.n,
            grows(part.on(dev@), h, cs, e as int),
            sent(part.on(dev@), h, cs, e as int, e + i),
            cs.len() == e + k,
            forall|i: int| 0 <= i < blocks_for(d@.len()) ==> #[trigger] cs[e + i] == piece(d@, i),
            d@.len() + LOAD <= usize::MAX,
            ok(part.on(dev@)),
            t0 == old(dev)@.trace.len(),
            dev@.trace.len() == t0 + i,
            forall|m: Media, i: int, y: Seq<u8>|
                #![trigger m.write(FRONT + place(m, h, i).p, y)]
                m.may.len() == part.n && ok(m) && e <= i < cs.len() ==> ok(m.write(FRONT + place(m, h, i).p, y)),
            forall|m: Media, img: Image| #[trigger] ok(m) && m.may.len() == part.n && grows(m, h, cs, e as int) && #[trigger] m.crash_image(img) ==> p(img),
        decreases k - i,
    {
        let ghost m = part.on(dev@);
        proof {
            part.lemma_wf(dev@);
            lemma_piece(d@, i as int);
            assert(cs[e + i] == piece(d@, i as int));
        }
        let q = go_exec(h.q, e + i, n);
        let from = i as usize * LOAD;
        let to = if i == k - 1 { d.len() } else { from + LOAD };
        let y = make(q, h.g, d.as_slice(), from, to, i == k - 1);
        proof {
            assert(y@ == made(m, h, e + i, cs[e + i]));
            lemma_grow_write(m, h, cs, e as int, e + i, y@);
        }
        if put(part, dev, FRONT + q.p, &y, Ghost(d0), Ghost(p)).is_err() {
            return Err(IoError);
        }
        i += 1;
    }
    Ok(())
}

// --- the ring ---

/// A ring log on its part of a device, which is passed to every call that needs it.
pub struct Ring {
    part: Part,
    /// There is a log; none before the first `turn` after `create`.
    live: bool,
    /// The slot that counts.
    v: bool,
    h: Head,
    /// The log's blocks.
    used: u64,
    buf: Vec<u8>,
    #[allow(dead_code)]
    cs: Ghost<Seq<Blk>>,
    #[allow(dead_code)]
    synced: Ghost<Records>,
    #[allow(dead_code)]
    buffered: Ghost<Records>,
}

/// A part that can hold a ring.
pub open spec fn holds_ring(p: Part) -> bool {
    wide(p.n as int) && p.lo + p.n <= u64::MAX
}

impl Ring {
    pub closed spec fn inv(&self, d: DiskState) -> bool {
        &&& holds_ring(self.part)
        &&& self.buf@ == encode(self.buffered@)
        &&& fit(self.buffered@)
        &&& self.buf@.len() + LOAD <= usize::MAX
        &&& self.h.q.p < ring_of(self.part.n as int)
        &&& self.used <= self.cap()
        &&& !self.live ==> self.used == 0 && self.buffered@.len() == 0
        &&& self.buf@.len() > 0 ==> blocks_for(self.buf@.len()) <= self.cap() - self.used
        &&& !d.dead ==> {
            &&& self.part.ready(d)
            &&& self.live ==> rests(self.part.on(d), self.v, self.h, self.cs@, self.synced@) && self.used == self.cs@.len()
            &&& !self.live ==> fits_in(self.part.on(d), self.h) && fresh(self.part.on(d), self.h, 0)
        }
    }

    pub closed spec fn part(&self) -> Part {
        self.part
    }

    /// There is a log, so it can grow: after `open` and `turn`, not yet after `create`.
    pub closed spec fn settled(&self) -> bool {
        self.live
    }

    /// What a crash leaves is known. Here that is the same; `Journal` has a state between the two.
    pub open spec fn sure(&self) -> bool {
        self.settled()
    }

    /// The generation of the log, which each of its blocks names. Each `turn` takes the next.
    pub closed spec fn gen(&self) -> u32 {
        self.h.g
    }

    /// The records.
    pub closed spec fn view(&self) -> WalView {
        WalView { synced: self.synced@, buffered: self.buffered@ }
    }

    /// Blocks not yet used by synced records.
    pub closed spec fn room(&self) -> int {
        if self.live {
            self.cap() - self.used
        } else {
            0
        }
    }

    /// Blocks a log can have. The ring has room for two such and one more.
    pub open spec fn cap(&self) -> int {
        cap_of(self.part().n as int)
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
        self.h.g
    }

    pub proof fn lemma_part(&self, d: DiskState)
        requires
            self.inv(d),
        ensures
            holds_ring(self.part()),
            !d.dead ==> self.part().ready(d),
            !d.dead && self.settled() ==> self@.synced.len() > 0,
            0 <= self.room() <= self.cap(),
    {
    }

    /// All records, synced and buffered, fit in the blocks of a log.
    pub proof fn lemma_size(&self, d: DiskState)
        requires
            self.inv(d),
            !d.dead,
            self.settled(),
        ensures
            encode(self@.synced + self@.buffered).len() == encode(self@.synced).len() + encode(self@.buffered).len(),
            encode(self@.synced + self@.buffered).len() <= LOAD * self.cap(),
    {
        lemma_encode_add(self@.synced, self@.buffered);
        let ps = loads(self.cs@);
        assert forall|i: int| 0 <= i < ps.len() implies (#[trigger] ps[i]).len() <= LOAD by {
            assert(self.cs@[i].data.len() <= LOAD);
        }
        lemma_loads_len(ps);
        lemma_more(self.buf@.len(), self.buf@.len());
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
        if !b.dead {
            let (p, m, w) = (self.part, self.part.on(a), self.part.on(b));
            p.lemma_wf(a);
            p.lemma_wf(b);
            assert forall|x: int, i: int, y: u8| 0 <= x < m.may.len() && 0 <= i < BLOCK && #[trigger] w.may[x][i].contains(y) implies m.may[x][i].contains(
                y,
            ) by {
                assert(tamer(a.media, b.media, p.lo + x));
                assert(b.media.may[p.lo + x][i].subset_of(a.media.may[p.lo + x][i]));
            }
            lemma_rest_tamer(m, w, self.v, self.h, self.cs@, self.synced@);
        }
    }

    /// Between operations a crash loses the buffered records and nothing else.
    pub proof fn lemma_quiet(&self, d: DiskState)
        requires
            self.inv(d),
            !d.dead,
            self.settled(),
        ensures
            self.part().ready(d),
            ring_sure(self.part().on(d)),
            forall|img: Image| #[trigger] self.part().on(d).crash_image(img) ==> ring_yields(img, self@.synced, self@.synced),
    {
        lemma_rest_image(self.part.on(d), self.v, self.h, self.cs@, self.synced@);
    }

    /// What stays as it is while the log grows.
    pub open spec fn same(self, o: Ring) -> bool {
        &&& self.part() == o.part()
        &&& self.gen() == o.gen()
        &&& self.settled() == o.settled()
    }

    /// Makes the ring's blocks such that a log can be written. There is none before the first `turn`.
    pub fn create<D: Disk>(part: Part, dev: &mut D) -> (r: Result<Ring, IoError>)
        requires
            part.ready(old(dev)@),
            holds_ring(part),
        ensures
            part.steps(old(dev)@, final(dev)@, any()),
            final(dev)@.dead == (r is Err),
            calls(old(dev)@, final(dev)@) <= part.n,
            r matches Ok(j) ==> j.inv(final(dev)@) && j.part() == part && !j.settled() && !j.sure() && j.gen() == 0,
            r is Err ==> old(dev)@.faulty,
    {
        let ghost d0 = dev@;
        let ghost p = any();
        proof {
            part.lemma_steps_refl(d0, p);
            part.lemma_wf(d0);
        }
        // no slot counts
        let mut zeros: Vec<u8> = Vec::with_capacity(BLOCK);
        while zeros.len() < BLOCK
            invariant
                zeros@.len() <= BLOCK,
            decreases BLOCK - zeros@.len(),
        {
            zeros.push(0);
        }
        put(part, dev, 0, &zeros, Ghost(d0), Ghost(p))?;
        let h = Head { q: Spot { p: 0, t: true }, g: 0 };
        wipe(part, dev, h, 0, Ghost(d0), Ghost(p), Ghost(|m: Media| true))?;
        let ghost m = part.on(dev@);
        proof {
            part.lemma_wf(dev@);
        }
        settle(part, dev, Ghost(d0), Ghost(p))?;
        proof {
            part.lemma_wf(dev@);
            lemma_wiped(m, h, 0);
            assert(encode(Seq::<Seq<u8>>::empty()) =~= Seq::empty());
        }
        let buf: Vec<u8> = Vec::new();
        assert(buf@ =~= encode(Seq::<Seq<u8>>::empty()));
        Ok(Ring { part, live: false, v: false, h, used: 0, buf, cs: Ghost(Seq::empty()), synced: Ghost(Seq::empty()), buffered: Ghost(Seq::empty()) })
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
            r is Ok ==> blocks_for(encode(final(self)@.buffered).len()) <= old(self).room(),
            r is Err ==> final(self)@.buffered == old(self)@.buffered,
            r matches Err(e) ==> e is Full && !old(self).fits(rec@.len()),
    {
        let ghost rs = self.buffered@;
        let ghost d = choose|d: DiskState| #[trigger] self.inv(d) && !d.dead;
        let ghost b0 = self.buf@;
        let (have, n) = (self.buf.len(), rec.len());
        if n > u32::MAX as usize || have > usize::MAX - LOAD - 4 || n > usize::MAX - LOAD - 4 - have {
            return Err(WalError::Full);
        }
        let room = self.cap_exec() - self.used;
        if blocks_exec(have + 4 + n) > room {
            return Err(WalError::Full);
        }
        push_le32(&mut self.buf, n as u32);
        push_range(&mut self.buf, rec, 0, n);
        proof {
            assert(rec@.subrange(0, n as int) =~= rec@);
            assert(self.buf@ =~= b0 + frame(rec@));
            lemma_push(rs, rec@);
            self.buffered@ = rs.push(rec@);
        }
        Ok(())
    }

    fn cap_exec(&self) -> (r: u64)
        requires
            holds_ring(self.part),
        ensures
            r == self.cap(),
    {
        self.part.n / 2 - self.part.n / 2 / 1361 - 3
    }

    /// A record of `n` bytes can be appended.
    pub open spec fn fits(&self, n: nat) -> bool {
        &&& n <= u32::MAX
        &&& encode(self@.buffered).len() + 4 + n + LOAD <= usize::MAX
        &&& blocks_for(encode(self@.buffered).len() + 4 + n) <= self.room()
    }

    pub fn free(&self) -> (r: u64)
        requires
            exists|d: DiskState| #[trigger] self.inv(d) && !d.dead,
        ensures
            r == self.room(),
    {
        let ghost d = choose|d: DiskState| #[trigger] self.inv(d) && !d.dead;
        if self.live {
            self.cap_exec() - self.used
        } else {
            0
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
        self.buf.len()
    }

    /// Whether every record is durable.
    pub fn idle(&self) -> (r: bool)
        requires
            exists|d: DiskState| #[trigger] self.inv(d) && !d.dead,
        ensures
            r == (self@.buffered.len() == 0),
    {
        let ghost d = choose|d: DiskState| #[trigger] self.inv(d) && !d.dead;
        self.buf.len() == 0
    }

    /// Makes every buffered record durable, all at once: a write for each block of them, and one flush.
    pub fn sync<D: Disk>(&mut self, dev: &mut D) -> (r: Result<(), IoError>)
        requires
            old(self).inv(old(dev)@),
            old(self).settled(),
            !old(dev)@.dead,
        ensures
            final(self).inv(final(dev)@),
            final(self).same(*old(self)),
            final(dev)@.dead == (r is Err),
            calls(old(dev)@, final(dev)@) <= blocks_for(encode(old(self)@.buffered).len()) + 1,
            r is Ok ==> calls(old(dev)@, final(dev)@) == if old(self)@.buffered.len() == 0 {
                0
            } else {
                blocks_for(encode(old(self)@.buffered).len()) + 1
            },
            r is Ok ==> final(self)@.synced == old(self)@.synced + old(self)@.buffered && final(self)@.buffered.len() == 0,
            r is Ok && old(self)@.buffered.len() > 0 ==> final(self).room() == old(self).room() - blocks_for(
                encode(old(self)@.buffered).len(),
            ),
            r is Err ==> old(dev)@.faulty,
            old(self).part().steps(
                old(dev)@,
                final(dev)@,
                |img: Image| ring_yields(img, old(self)@.synced, old(self)@.synced + old(self)@.buffered),
            ),
    {
        hide(ring_yields);
        hide(batch);
        hide(grows);
        hide(seated);
        let ghost d0 = dev@;
        let part = self.part;
        let ghost (v, h, cs) = (self.v, self.h, self.cs@);
        let ghost a = self@.synced;
        let ghost b = a + self@.buffered;
        let ghost p = |img: Image| ring_yields(img, a, b);
        proof {
            part.lemma_steps_refl(d0, p);
        }
        if self.buf.len() == 0 {
            assert(a + self@.buffered =~= a);
            return Ok(());
        }
        let ghost d = self.buf@;
        let ghost more = pieces(d);
        let ghost all = cs + more;
        let ghost e = cs.len() as int;
        let ghost ok = |m: Media| seated(m, v, h);
        proof {
            part.lemma_wf(d0);
            lemma_sync_start(part.on(d0), h, cs, a, self.buffered@, d);
            lemma_sync_images(part.n as int, v, h, all, e, a, b, ok, p);
        }
        let k = blocks_exec(self.buf.len());
        let r = send(part, dev, self.h, &self.buf, self.used, Ghost(all), Ghost(ok), Ghost(d0), Ghost(p));
        if r.is_err() {
            return Err(IoError);
        }
        let ghost m = part.on(dev@);
        proof {
            part.lemma_wf(dev@);
        }
        let r = settle(part, dev, Ghost(d0), Ghost(p));
        if r.is_err() {
            return Err(IoError);
        }
        proof {
            lemma_sync_done(m, v, h, all, e, a, b);
            assert(encode(Seq::<Seq<u8>>::empty()) =~= Seq::empty());
        }
        self.buf = Vec::new();
        self.used = self.used + k;
        self.cs = Ghost(all);
        self.synced = Ghost(b);
        self.buffered = Ghost(Seq::empty());
        assert(self.buf@ =~= encode(Seq::<Seq<u8>>::empty()));
        Ok(())
    }

    /// `turn` can be given `rs`.
    pub open spec fn takes(&self, rs: Records) -> bool {
        &&& blocks_for(encode(rs).len()) <= self.cap()
        &&& encode(rs).len() + LOAD <= usize::MAX
        &&& forall|i: int| 0 <= i < rs.len() ==> (#[trigger] rs[i]).len() <= u32::MAX
    }

    /// The most calls `turn` makes for `n` bytes of records.
    pub open spec fn turn_calls(&self, n: nat) -> int {
        blocks_for(n) + 4int
    }

    /// Replaces the log by one with the records `recs`, of the next generation, atomically. What was buffered is dropped. `Journal` wants the first record to
    /// name the generation; here every block does, so the records may be any.
    pub fn turn<D: Disk>(&mut self, dev: &mut D, recs: &Vec<Vec<u8>>) -> (r: Result<(), WalError>)
        requires
            old(self).inv(old(dev)@),
            !old(dev)@.dead,
            recs@.len() > 0,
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
                &&& final(self).room() == final(self).cap() - blocks_for(encode(rs).len())
            },
            calls(old(dev)@, final(dev)@) <= old(self).turn_calls(encode(recs@.map_values(|x: Vec<u8>| x@)).len()),
            old(self).part().steps(old(dev)@, final(dev)@, any()),
            old(self).sure() ==> old(self).part().steps(
                old(dev)@,
                final(dev)@,
                ring_turns(old(self).part().on(old(dev)@), recs@.map_values(|x: Vec<u8>| x@)),
            ),
    {
        hide(ring_turns);
        hide(batch);
        hide(grows);
        hide(Ring::takes);
        let ghost d0 = dev@;
        let part = self.part;
        let ghost m0 = part.on(d0);
        let ghost rs = recs@.map_values(|x: Vec<u8>| x@);
        let ghost live = self.live;
        let ghost p = if live {
            ring_turns(m0, rs)
        } else {
            any()
        };
        let ghost old_ = Old { live, v: self.v, h: self.h, cs: self.cs@, rs: self.synced@ };
        proof {
            part.lemma_steps_refl(d0, any());
            part.lemma_steps_refl(d0, p);
        }
        let d = match gather(recs, self.cap_exec()) {
            Some(d) => d,
            None => {
                proof {
                    reveal(Ring::takes);
                }
                return Err(WalError::Full);
            },
        };
        let k = blocks_exec(d.len());
        let ghost new = pieces(d@);
        let n = part.n - FRONT;
        let h = Head { q: go_exec(self.h.q, self.used, n), g: next_exec(self.h.g) };
        proof {
            part.lemma_wf(d0);
            lemma_turn_start(m0, old_, h, d@, rs);
            lemma_turn_images(part.n as int, m0, old_, h, new, rs, p);
        }
        let ghost ok = |m: Media| old_.stays(m, h);
        if send(part, dev, h, &d, 0, Ghost(new), Ghost(ok), Ghost(d0), Ghost(p)).is_err() {
            proof {
                part.lemma_steps_weaken(d0, dev@, p, any());
            }
            return Err(WalError::Io);
        }
        let ghost m1 = part.on(dev@);
        let y = make_slot(h);
        proof {
            part.lemma_wf(dev@);
            lemma_turn_slot(m1, old_, h, new, y@);
        }
        let b = slot_exec(!self.v);
        let ghost m2 = m1.write(b as int, y@);
        proof {
            assert forall|img: Image| #[trigger] m2.crash_image(img) implies p(img) by {
                assert(ok(m2));
            }
        }
        if put(part, dev, b, &y, Ghost(d0), Ghost(p)).is_err() {
            proof {
                part.lemma_steps_weaken(d0, dev@, p, any());
            }
            return Err(WalError::Io);
        }
        proof {
            part.lemma_wf(dev@);
        }
        if settle(part, dev, Ghost(d0), Ghost(p)).is_err() {
            proof {
                part.lemma_steps_weaken(d0, dev@, p, any());
            }
            return Err(WalError::Io);
        }
        let ghost m3 = part.on(dev@);
        let y = make_choice(!self.v);
        proof {
            part.lemma_wf(dev@);
            lemma_turn_flush(m2, old_, h, new);
            lemma_turn_change(m0, m3, m3.write(0, y@), old_, h, new, rs, p);
        }
        if put(part, dev, 0, &y, Ghost(d0), Ghost(p)).is_err() {
            proof {
                part.lemma_steps_weaken(d0, dev@, p, any());
            }
            return Err(WalError::Io);
        }
        let ghost m4 = part.on(dev@);
        proof {
            part.lemma_wf(dev@);
        }
        let r = settle(part, dev, Ghost(d0), Ghost(p));
        proof {
            part.lemma_steps_weaken(d0, dev@, p, any());
        }
        if r.is_err() {
            return Err(WalError::Io);
        }
        proof {
            lemma_turn_done(m3, m4, old_, h, new, rs);
            assert(encode(Seq::<Seq<u8>>::empty()) =~= Seq::empty());
        }
        self.live = true;
        self.v = !self.v;
        self.h = h;
        self.used = k;
        self.buf = Vec::new();
        self.cs = Ghost(new);
        self.synced = Ghost(rs);
        self.buffered = Ghost(Seq::empty());
        assert(self.buf@ =~= encode(Seq::<Seq<u8>>::empty()));
        Ok(())
    }
}

/// One more record.
proof fn lemma_push(rs: Records, x: Seq<u8>)
    requires
        fit(rs),
        x.len() <= u32::MAX,
    ensures
        encode(rs.push(x)) == encode(rs) + frame(x),
        encode(rs.push(x)).len() == encode(rs).len() + 4 + x.len(),
        fit(rs.push(x)),
{
    assert(rs.push(x).drop_last() =~= rs);
    assert forall|i: int| 0 <= i < rs.push(x).len() implies (#[trigger] rs.push(x)[i]).len() <= u32::MAX by {
        if i < rs.len() {
            assert(rs.push(x)[i] == rs[i]);
        }
    }
}

/// Less than the blocks have.
proof fn lemma_loads_len(ps: Seq<Seq<u8>>)
    requires
        forall|i: int| 0 <= i < ps.len() ==> (#[trigger] ps[i]).len() <= LOAD,
    ensures
        flat(ps).len() <= LOAD * ps.len(),
    decreases ps.len(),
{
    if ps.len() > 0 {
        let t = ps.drop_last();
        assert forall|i: int| 0 <= i < t.len() implies (#[trigger] t[i]).len() <= LOAD by {
            assert(t[i] == ps[i]);
        }
        lemma_loads_len(t);
        assert(ps[ps.len() - 1].len() <= LOAD);
    }
}

/// Before the first write of a commit.
proof fn lemma_sync_start(m: Media, h: Head, cs: Seq<Blk>, a: Records, w: Records, d: Seq<u8>)
    requires
        grows(m, h, cs, cs.len() as int),
        batch(cs, cs.len() as int, a, a),
        d == encode(w),
        fit(w),
        cs.len() + blocks_for(d.len()) <= cap_of(m.may.len() as int),
    ensures
        grows(m, h, cs + pieces(d), cs.len() as int),
        sending(cs + pieces(d), cs.len() as int, d),
        batch(cs + pieces(d), cs.len() as int, a, a + w),
{
    let (e, more) = (cs.len() as int, pieces(d));
    let all = cs + more;
    lemma_pieces(d);
    assert forall|j: int| 0 <= j < more.len() implies (#[trigger] more[j]).data.len() <= LOAD by {
        lemma_piece(d, j);
    }
    lemma_extend(m, h, cs, more);
    lemma_joined(cs, more, a, w);
    assert(all.take(e) =~= cs);
    assert(cs.take(e) =~= cs);
    assert forall|j: int| e <= j < all.len() - 1 implies !(#[trigger] all[j]).last by {
        assert(all[j] == more[j - e]);
    }
    assert(e > 0 ==> all[e - 1] == cs.last());
    assert(all.last() == more.last());
}

/// The commit is durable.
proof fn lemma_sync_done(m: Media, v: bool, h: Head, all: Seq<Blk>, e: int, a: Records, b: Records)
    requires
        m.wf(),
        seated(m, v, h),
        grows(m, h, all, e),
        sent(m, h, all, e, all.len() as int),
        batch(all, e, a, b),
        e < all.len(),
    ensures
        rests(m.flushed(), v, h, all, b),
{
    lemma_grow_flush(m, h, all, e);
    lemma_settled(m);
    assert(all.take(all.len() as int) =~= all);
}

/// What `send` needs to know of a commit.
proof fn lemma_sync_images(
    n: int,
    v: bool,
    h: Head,
    all: Seq<Blk>,
    e: int,
    a: Records,
    b: Records,
    ok: spec_fn(Media) -> bool,
    p: spec_fn(Image) -> bool,
)
    requires
        wide(n),
        h.q.p < ring_of(n),
        batch(all, e, a, b),
        all.len() <= cap_of(n),
        ok == (|m: Media| seated(m, v, h)),
        p == (|img: Image| ring_yields(img, a, b)),
    ensures
        forall|m: Media, i: int, y: Seq<u8>|
            #![trigger m.write(FRONT + place(m, h, i).p, y)]
            m.may.len() == n && ok(m) && e <= i < all.len() ==> ok(m.write(FRONT + place(m, h, i).p, y)),
        forall|m: Media, img: Image| #[trigger] ok(m) && m.may.len() == n && grows(m, h, all, e) && #[trigger] m.crash_image(img) ==> p(img),
{
    assert forall|m: Media, img: Image| #[trigger] ok(m) && m.may.len() == n && grows(m, h, all, e) && #[trigger] m.crash_image(img) implies p(img) by {
        lemma_grow_image(m, v, h, all, e, a, b, img);
    }
}

/// Blocks `from .. to` of the ring, counted from where the log starts, were written so that they can be written.
spec fn wiped(m: Media, h: Head, from: int, to: int) -> bool {
    forall|j: int| from <= j < to ==> !m.loose[FRONT + place(m, h, j).p] && aged(m.cur[FRONT + #[trigger] place(m, h, j).p], place(m, h, j).t)
}

/// And that is durable.
proof fn lemma_wiped(m: Media, h: Head, from: int)
    requires
        m.wf(),
        fits_in(m, h),
        0 <= from,
        wiped(m, h, from, ring_of(m.may.len() as int)),
    ensures
        fits_in(m.flushed(), h),
        fresh(m.flushed(), h, from),
{
    let f = m.flushed();
    let n = ring_of(m.may.len() as int);
    lemma_settled(m);
    assert forall|j: int| from <= j < n implies stale(#[trigger] may_at(f, h, j), place(f, h, j).t) by {
        lemma_spot(h.q, j, n);
        lemma_wiped_one(m, FRONT + place(m, h, j).p, place(m, h, j).t);
    }
}

proof fn lemma_wiped_one(m: Media, b: int, t: bool)
    requires
        m.wf(),
        0 <= b < m.may.len(),
        !m.loose[b],
        aged(m.cur[b], t),
    ensures
        stale(m.flushed().may[b], t),
{
    reveal(stale);
    let f = m.flushed();
    assert forall|i: int, x: u8| 0 <= i < BLOCK && #[trigger] f.may[b][i].contains(x) implies !marked(x, t) by {
        assert(f.may[b][i] == set![m.cur[b][i]]);
    }
}

/// Writes every block of the ring from `from` on, counted from where the log starts, so that none of its bytes has the phase it will be
/// written in. `ok` holds of the device meanwhile, and gives `p`.
fn wipe<D: Disk>(
    part: Part,
    dev: &mut D,
    h: Head,
    from: u64,
    Ghost(d0): Ghost<DiskState>,
    Ghost(p): Ghost<spec_fn(Image) -> bool>,
    Ghost(ok): Ghost<spec_fn(Media) -> bool>,
) -> (r: Result<(), IoError>)
    requires
        part.ready(d0),
        part.ready(old(dev)@),
        part.steps(d0, old(dev)@, p),
        wide(part.n as int),
        h.q.p < ring_of(part.n as int),
        from <= ring_of(part.n as int),
        ok(part.on(old(dev)@)),
        forall|m: Media, j: int, y: Seq<u8>|
            #![trigger m.write(FRONT + place(m, h, j).p, y)]
            m.may.len() == part.n && m.wf() && ok(m) && from <= j < ring_of(part.n as int) && aged(y, place(m, h, j).t) ==> ok(
                m.write(FRONT + place(m, h, j).p, y),
            ),
        forall|m: Media, img: Image| #[trigger] ok(m) && m.may.len() == part.n && #[trigger] m.crash_image(img) ==> p(img),
    ensures
        part.steps(d0, final(dev)@, p),
        final(dev)@.dead == (r is Err),
        r is Err ==> d0.faulty,
        calls(old(dev)@, final(dev)@) <= part.n - FRONT - from,
        r is Ok ==> {
            let m = part.on(final(dev)@);
            &&& part.ready(final(dev)@)
            &&& ok(m)
            &&& fits_in(m, h)
            &&& wiped(m, h, from as int, ring_of(part.n as int))
        },
{
    let n = part.n - FRONT;
    let mut j = from;
    let ghost t0 = dev@.trace.len();
    proof {
        part.lemma_wf(dev@);
    }
    while j < n
        invariant
            from <= j <= n,
            n == part.n - FRONT,
            wide(part.n as int),
            h.q.p < n,
            part.ready(d0),
            part.ready(dev@),
            part.steps(d0, dev@, p),
            part.on(dev@).may.len() == part.n,
            part.on(dev@).cur.len() == part.n,
            t0 == old(dev)@.trace.len(),
            dev@.trace.len() == t0 + j - from,
            ok(part.on(dev@)),
            wiped(part.on(dev@), h, from as int, j as int),
            forall|m: Media, j: int, y: Seq<u8>|
                #![trigger m.write(FRONT + place(m, h, j).p, y)]
                m.may.len() == part.n && m.wf() && ok(m) && from <= j < ring_of(part.n as int) && aged(y, place(m, h, j).t) ==> ok(
                    m.write(FRONT + place(m, h, j).p, y),
                ),
            forall|m: Media, img: Image| #[trigger] ok(m) && m.may.len() == part.n && #[trigger] m.crash_image(img) ==> p(img),
        decreases n - j,
    {
        let ghost m = part.on(dev@);
        proof {
            part.lemma_wf(dev@);
            lemma_spot(h.q, j as int, n as int);
        }
        let q = go_exec(h.q, j, n);
        let y = blank(q.t);
        let ghost w = m.write(FRONT + place(m, h, j as int).p, y@);
        assert(w.may.len() == m.may.len());
        assert(ok(w));
        if put(part, dev, FRONT + q.p, &y, Ghost(d0), Ghost(p)).is_err() {
            return Err(IoError);
        }
        proof {
            assert forall|i: int| from <= i < j + 1 implies !w.loose[FRONT + place(w, h, i).p] && aged(
                w.cur[FRONT + #[trigger] place(w, h, i).p],
                place(w, h, i).t,
            ) by {
                if i < j {
                    assert(aged(m.cur[FRONT + place(m, h, i).p], place(m, h, i).t));
                    assert(h.q.go(i, n as int).p != h.q.go(j as int, n as int).p);
                }
            }
        }
        j += 1;
    }
    Ok(())
}

/// The records as one string, if that fits in `cap` blocks.
fn gather(recs: &Vec<Vec<u8>>, cap: u64) -> (r: Option<Vec<u8>>)
    requires
        recs@.len() > 0,
    ensures
        ({
            let rs = recs@.map_values(|x: Vec<u8>| x@);
            match r {
                Some(d) => d@ == encode(rs) && fit(rs) && d@.len() + LOAD <= usize::MAX && blocks_for(d@.len()) <= cap,
                None => !(blocks_for(encode(rs).len()) <= cap && encode(rs).len() + LOAD <= usize::MAX && forall|i: int|
                    0 <= i < rs.len() ==> (#[trigger] rs[i]).len() <= u32::MAX),
            }
        }),
{
    let ghost rs = recs@.map_values(|x: Vec<u8>| x@);
    let mut d: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    assert(rs.take(0) =~= Seq::empty());
    while i < recs.len()
        invariant
            i <= recs@.len(),
            rs == recs@.map_values(|x: Vec<u8>| x@),
            d@ == encode(rs.take(i as int)),
            d@.len() + LOAD <= usize::MAX,
            forall|j: int| 0 <= j < i ==> (#[trigger] rs[j]).len() <= u32::MAX,
        decreases recs@.len() - i,
    {
        let x = &recs[i];
        let (have, n) = (d.len(), x.len());
        proof {
            lemma_encode_take(rs, i + 1);
            assert(rs.take(i + 1).drop_last() =~= rs.take(i as int));
            assert(rs.take(i + 1).last() == x@);
            assert(rs[i as int] == x@);
        }
        if n > u32::MAX as usize || have > usize::MAX - LOAD - 4 || n > usize::MAX - LOAD - 4 - have {
            return None;
        }
        let ghost d0 = d@;
        push_le32(&mut d, n as u32);
        push_range(&mut d, x.as_slice(), 0, n);
        assert(x@.subrange(0, n as int) =~= x@);
        assert(d@ =~= d0 + frame(x@));
        i += 1;
    }
    assert(rs.take(i as int) =~= rs);
    if blocks_exec(d.len()) > cap {
        return None;
    }
    Some(d)
}

/// The log that a turn replaces, if there is one.
#[allow(dead_code)]
ghost struct Old {
    live: bool,
    v: bool,
    h: Head,
    cs: Seq<Blk>,
    rs: Records,
}

impl Old {
    /// It is as it was, and the new one starts behind it.
    spec fn stays(self, m: Media, h: Head) -> bool {
        &&& wide(m.may.len() as int)
        &&& self.live ==> old_log(m, self.v, self.h, self.cs, self.rs) && h == after_log(m, self.h, self.cs.len() as int)
    }
}

proof fn lemma_turn_start(m: Media, o: Old, h: Head, d: Seq<u8>, rs: Records)
    requires
        o.live ==> rests(m, o.v, o.h, o.cs, o.rs),
        !o.live ==> fits_in(m, o.h) && fresh(m, o.h, 0),
        o.live || h.q == o.h.q,
        o.live ==> h == after_log(m, o.h, o.cs.len() as int),
        d == encode(rs),
        fit(rs),
        rs.len() > 0,
        blocks_for(d.len()) <= cap_of(m.may.len() as int),
    ensures
        o.stays(m, h),
        grows(m, h, pieces(d), 0),
        sending(pieces(d), 0, d),
        batch(pieces(d), pieces(d).len() as int, rs, rs),
        pieces(d).len() > 0,
{
    let new = pieces(d);
    lemma_pieces(d);
    assert forall|j: int| 0 <= j < new.len() implies (#[trigger] new[j]).data.len() <= LOAD by {
        lemma_piece(d, j);
    }
    if o.live {
        lemma_next_fresh(m, o.h, o.cs);
    } else {
        assert forall|j: int| 0 <= j < ring_of(m.may.len() as int) implies stale(#[trigger] may_at(m, h, j), place(m, h, j).t) by {
            assert(may_at(m, h, j) == may_at(m, o.h, j));
        }
    }
    lemma_begin(m, h, new);
    assert(new.take(new.len() as int) =~= new);
}

/// What `send` needs to know of a turn.
proof fn lemma_turn_images(n: int, m0: Media, o: Old, h: Head, new: Seq<Blk>, rs: Records, p: spec_fn(Image) -> bool)
    requires
        wide(n),
        m0.wf(),
        o.live ==> rests(m0, o.v, o.h, o.cs, o.rs),
        0 < new.len() <= cap_of(n),
        p == (if o.live {
            ring_turns(m0, rs)
        } else {
            any()
        }),
    ensures
        forall|m: Media, i: int, y: Seq<u8>|
            #![trigger m.write(FRONT + place(m, h, i).p, y)]
            m.may.len() == n && o.stays(m, h) && 0 <= i < new.len() ==> o.stays(m.write(FRONT + place(m, h, i).p, y), h),
        forall|m: Media, img: Image|
            #[trigger] o.stays(m, h) && m.may.len() == n && grows(m, h, new, 0) && #[trigger] m.crash_image(img) ==> p(img),
{
    assert forall|m: Media, i: int, y: Seq<u8>|
        #![trigger m.write(FRONT + place(m, h, i).p, y)]
        m.may.len() == n && o.stays(m, h) && 0 <= i < new.len() implies o.stays(m.write(FRONT + place(m, h, i).p, y), h) by {
        if o.live {
            lemma_spot(o.h.q, o.cs.len() as int, ring_of(n));
            lemma_spot(h.q, i, ring_of(n));
            lemma_old_write(m, o.v, o.h, o.cs, o.rs, FRONT + place(m, h, i).p, y);
        }
    }
    assert forall|m: Media, img: Image|
        #[trigger] o.stays(m, h) && m.may.len() == n && grows(m, h, new, 0) && #[trigger] m.crash_image(img) implies p(img) by {
        if o.live {
            lemma_old_image(m, o.v, o.h, o.cs, o.rs, new, img);
            lemma_turn_yields(m0, o, rs, img);
        }
    }
}

proof fn lemma_turn_yields(m0: Media, o: Old, rs: Records, img: Image)
    requires
        m0.wf(),
        rests(m0, o.v, o.h, o.cs, o.rs),
        ring_yields(img, o.rs, o.rs) || ring_yields(img, o.rs, rs),
    ensures
        ring_turns(m0, rs)(img),
{
    lemma_rest_could(m0, o.v, o.h, o.cs, o.rs);
}

/// The slot not in use is written.
proof fn lemma_turn_slot(m: Media, o: Old, h: Head, new: Seq<Blk>, y: Seq<u8>)
    requires
        o.stays(m, h),
        grows(m, h, new, 0),
        sent(m, h, new, 0, new.len() as int),
        m.wf(),
    ensures
        o.stays(m.write(slot_at(!o.v), y), h),
        grows(m.write(slot_at(!o.v), y), h, new, 0),
        sent(m.write(slot_at(!o.v), y), h, new, 0, new.len() as int),
        placed(m.write(slot_at(!o.v), y), slot_at(!o.v), y),
{
    let b = slot_at(!o.v);
    let w = m.write(b, y);
    let n = ring_of(m.may.len() as int);
    if o.live {
        lemma_old_write(m, o.v, o.h, o.cs, o.rs, b, y);
    }
    lemma_front_write(m, h, new, 0, b, y);
}

/// A write before the ring leaves what is in the ring.
proof fn lemma_front_write(m: Media, h: Head, new: Seq<Blk>, e: int, b: int, y: Seq<u8>)
    requires
        grows(m, h, new, e),
        m.wf(),
        0 <= b < FRONT,
    ensures
        grows(m.write(b, y), h, new, e),
        sent(m, h, new, 0, new.len() as int) ==> sent(m.write(b, y), h, new, 0, new.len() as int),
{
    let w = m.write(b, y);
    assert(w.may.len() == m.may.len());
    assert forall|j: int| 0 <= j < e implies fixed(may_at(w, h, j), made(w, h, j, #[trigger] new[j])) by {
        assert(fixed(may_at(m, h, j), made(m, h, j, new[j])));
    }
    assert forall|j: int| e <= j < new.len() implies tame(may_at(w, h, j), text(place(w, h, j).p as int, h.g, #[trigger] new[j]), place(w, h, j).t) by {
        assert(tame(may_at(m, h, j), text(place(m, h, j).p as int, h.g, new[j]), place(m, h, j).t));
    }
    assert forall|j: int| new.len() <= j < ring_of(m.may.len() as int) implies stale(#[trigger] may_at(w, h, j), place(w, h, j).t) by {
        assert(stale(may_at(m, h, j), place(m, h, j).t));
    }
    if sent(m, h, new, 0, new.len() as int) {
        assert forall|j: int| 0 <= j < new.len() implies placed(w, FRONT + place(w, h, j).p, made(w, h, j, #[trigger] new[j])) by {
            assert(placed(m, FRONT + place(m, h, j).p, made(m, h, j, new[j])));
        }
    }
}

/// The new log and its slot are flushed.
proof fn lemma_turn_flush(m: Media, o: Old, h: Head, new: Seq<Blk>)
    requires
        m.wf(),
        o.stays(m, h),
        grows(m, h, new, 0),
        sent(m, h, new, 0, new.len() as int),
        placed(m, slot_at(!o.v), slot(h)),
    ensures
        o.stays(m.flushed(), h),
        grows(m.flushed(), h, new, new.len() as int),
        fixed(m.flushed().may[slot_at(!o.v)], slot(h)),
{
    if o.live {
        lemma_old_flush(m, o.v, o.h, o.cs, o.rs);
    }
    lemma_grow_flush(m, h, new, 0);
    lemma_settled(m);
}

/// The other slot is made the one that counts.
proof fn lemma_turn_change(m0: Media, m: Media, w: Media, o: Old, h: Head, new: Seq<Blk>, rs: Records, p: spec_fn(Image) -> bool)
    requires
        m0.wf(),
        o.live ==> rests(m0, o.v, o.h, o.cs, o.rs),
        m.wf(),
        o.stays(m, h),
        grows(m, h, new, new.len() as int),
        fixed(m.may[slot_at(!o.v)], slot(h)),
        batch(new, new.len() as int, rs, rs),
        new.len() > 0,
        p == (if o.live {
            ring_turns(m0, rs)
        } else {
            any()
        }),
        w == m.write(0, choice(!o.v)),
    ensures
        forall|img: Image| #[trigger] w.crash_image(img) ==> p(img),
{
    assert forall|img: Image| #[trigger] w.crash_image(img) implies p(img) by {
        if o.live {
            lemma_change_image(m, o.v, o.h, o.cs, o.rs, new, rs, img);
            lemma_turn_yields(m0, o, rs, img);
        }
    }
}

proof fn lemma_turn_done(m: Media, w: Media, o: Old, h: Head, new: Seq<Blk>, rs: Records)
    requires
        m.wf(),
        grows(m, h, new, new.len() as int),
        fixed(m.may[slot_at(!o.v)], slot(h)),
        batch(new, new.len() as int, rs, rs),
        w == m.write(0, choice(!o.v)),
        w.wf(),
    ensures
        rests(w.flushed(), !o.v, h, new, rs),
{
    lemma_front_write(m, h, new, new.len() as int, 0, choice(!o.v));
    assert(sent(w, h, new, new.len() as int, new.len() as int));
    lemma_grow_flush(w, h, new, new.len() as int);
    lemma_settled(w);
    assert(placed(w, 0, choice(!o.v)));
    assert(w.may[slot_at(!o.v)] == m.may[slot_at(!o.v)]);
    assert(fixed(w.may[slot_at(!o.v)], slot(h)));
}

// --- the proofs about `open` ---
//
// `m0` is what the device holds when it is opened, `u` one way to read all of it: what the reads found. The slot is written back first, and
// flushed, so that no later read finds the other log; then the blocks of the log, so that they are certain; then the block behind it is made one that did not land,
// and flushed: from then on the log ends there, whatever lies behind; then all others. Each step needs the one before to be durable.

/// `u` is what reads may find.
spec fn viewed(m: Media, u: Image) -> bool {
    &&& u.len() == m.may.len()
    &&& forall|b: int| 0 <= b < u.len() ==> m.shows(b, #[trigger] u[b]) && block_image(m.may[b], u[b])
}

proof fn lemma_view_flush(m: Media, u: Image)
    requires
        m.wf(),
        viewed(m, u),
    ensures
        viewed(m.flushed(), u),
{
    let f = m.flushed();
    lemma_flushed(m);
    assert forall|b: int| 0 <= b < u.len() implies f.shows(b, #[trigger] u[b]) && block_image(f.may[b], u[b]) by {
        assert(m.shows(b, u[b]) && block_image(m.may[b], u[b]));
        lemma_shows(f, b, u[b]);
    }
}

proof fn lemma_view_write(m: Media, u: Image, b: int, y: Seq<u8>)
    requires
        m.wf(),
        viewed(m, u),
        0 <= b < m.may.len(),
        y.len() == BLOCK,
    ensures
        viewed(m.write(b, y), u.update(b, y)),
{
    let (w, x) = (m.write(b, y), u.update(b, y));
    lemma_write_wf(m, b, y);
    assert forall|c: int| 0 <= c < x.len() implies w.shows(c, #[trigger] x[c]) && block_image(w.may[c], x[c]) by {
        if c == b {
            lemma_shows(w, c, x[c]);
        } else {
            assert(m.shows(c, u[c]) && block_image(m.may[c], u[c]));
        }
    }
}

/// Every image of `m` has a log at `h` that can be read, as what recovery could yield at `m0`.
spec fn told(m: Media, m0: Media, h: Head) -> bool {
    forall|img: Image| #[trigger] m.crash_image(img) ==> tells_of(img, m0, h)
}

spec fn tells_of(img: Image, m0: Media, h: Head) -> bool {
    sound(img, h) && forall|rs: Records| #[trigger] finds(img, h, rs) ==> ring_could(m0, rs)
}

/// With a slot that is certain, that is all that recovery needs.
proof fn lemma_tells_of(m: Media, m0: Media, v: bool, h: Head, img: Image)
    requires
        fits_in(m, h),
        seated(m, v, h),
        m.crash_image(img),
    ensures
        tells_of(img, m0, h) == ring_reopens(m0)(img),
{
    lemma_seated(m, v, h, img);
    lemma_fixed_names(m, v, img);
    if ring_good(img) {
        assert(names(img[0], v));
        let k = choose|k: Head| #[trigger] starts_at(img, v, k) && sound(img, k);
        assert(k == h);
    }
    assert forall|rs: Records| #[trigger] finds(img, h, rs) implies ring_reads(img, rs) by {
        assert(names(img[0], v) && starts_at(img, v, h));
    }
    if ring_reopens(m0)(img) {
        assert forall|rs: Records| #[trigger] finds(img, h, rs) implies ring_could(m0, rs) by {
            assert(ring_reads(img, rs));
        }
    }
}

proof fn lemma_fixed_names(m: Media, v: bool, img: Image)
    requires
        fixed(m.may[0], choice(v)),
        m.crash_image(img),
        m.may.len() > 0,
    ensures
        names(img[0], v),
{
    assert(block_image(m.may[0], img[0]));
    lemma_fixed(m.may[0], choice(v), img[0]);
}

/// Slot `v` is written as it was read: that adds nothing.
proof fn lemma_slot_again(m0: Media, u: Image, v: bool, h: Head)
    requires
        wide(m0.may.len() as int),
        viewed(m0, u),
        starts_at(u, v, h),
    ensures
        forall|img: Image| #[trigger] m0.write(slot_at(v), slot(h)).crash_image(img) ==> m0.crash_image(img),
{
    let b = slot_at(v);
    let w = m0.write(b, slot(h));
    assert forall|img: Image| #[trigger] w.crash_image(img) implies m0.crash_image(img) by {
        assert forall|x: int| 0 <= x < img.len() implies block_image(m0.may[x], #[trigger] img[x]) by {
            assert(block_image(w.may[x], img[x]));
            if x == b {
                assert(block_image(m0.may[b], u[b]));
                assert forall|i: int| 0 <= i < BLOCK implies (#[trigger] m0.may[b][i]).contains(img[b][i]) by {
                    assert(w.may[b][i].contains(img[b][i]));
                    assert(m0.may[b][i].contains(u[b][i]));
                }
            }
        }
    }
}

/// While the choice is written again: an image that has the same but for block 0 could be there before, and there recovery takes the same slot.
proof fn lemma_choice_base(m0: Media, m: Media, u: Image, v: bool, img: Image, i: int) -> (base: Image)
    requires
        wide(m0.may.len() as int),
        viewed(m0, u),
        names(u[0], v),
        m.may.len() == m0.may.len(),
        forall|x: Image| #[trigger] m.crash_image(x) ==> m0.crash_image(x),
        m.may[0] == m0.may[0],
        m.write(0, choice(v)).crash_image(img),
        i == 0 || i == 8 || i == 16,
    ensures
        m0.crash_image(base),
        forall|x: int| 1 <= x < img.len() ==> base[x] == img[x],
        base.len() == img.len(),
        img[0][i] == code(v) ==> names(base[0], v),
        img[0][i] != code(v) ==> base[0][i] == img[0][i],
{
    let w = m.write(0, choice(v));
    assert(block_image(w.may[0], img[0]));
    assert(w.may[0][i].contains(img[0][i]));
    assert(m.may[0][i].insert(choice(v)[i]).contains(img[0][i]));
    let x0 = if img[0][i] == code(v) {
        u[0]
    } else {
        u[0].update(i, img[0][i])
    };
    let base = img.update(0, x0);
    assert(m.crash_image(base)) by {
        assert(block_image(m0.may[0], u[0]));
        assert forall|b: int| 0 <= b < base.len() implies block_image(m.may[b], #[trigger] base[b]) by {
            if b != 0 {
                assert(block_image(w.may[b], img[b]));
            } else {
                assert forall|k: int| 0 <= k < BLOCK implies (#[trigger] m.may[0][k]).contains(x0[k]) by {
                    assert(m0.may[0][k].contains(u[0][k]));
                }
            }
        }
    }
    base
}

proof fn lemma_choice_again(m0: Media, m: Media, u: Image, v: bool, img: Image)
    requires
        wide(m0.may.len() as int),
        viewed(m0, u),
        names(u[0], v),
        m.may.len() == m0.may.len(),
        forall|x: Image| #[trigger] m.crash_image(x) ==> m0.crash_image(x),
        m.may[0] == m0.may[0],
        ring_sure(m0),
        m.write(0, choice(v)).crash_image(img),
    ensures
        ring_reopens(m0)(img),
{
    assert(copy(0) == 0 && copy(1) == 8 && copy(2) == 16);
    assert(elects(img[0])) by {
        assert forall|k: int| 0 <= k < 3 implies img[0][#[trigger] copy(k)] == code(false) || img[0][copy(k)] == code(true) by {
            let base = lemma_choice_base(m0, m, u, v, img, copy(k));
            assert(ring_good(base));
            assert(base[0][copy(k)] == code(false) || base[0][copy(k)] == code(true));
        }
    }
    assert forall|w: bool| #[trigger] names(img[0], w) implies exists|h: Head| #[trigger] starts_at(img, w, h) && sound(img, h) by {
        let base = lemma_choice_named(m0, m, u, v, img, w);
        assert(ring_good(base));
        assert(names(base[0], w));
        let h = choose|h: Head| #[trigger] starts_at(base, w, h) && sound(base, h);
        lemma_same_ring(base, img, h);
        assert(starts_at(img, w, h) && sound(img, h));
    }
    assert forall|rs: Records| #[trigger] ring_reads(img, rs) implies ring_could(m0, rs) by {
        let (w, h) = choose|w: bool, h: Head| #[trigger] names(img[0], w) && #[trigger] starts_at(img, w, h) && finds(img, h, rs);
        let base = lemma_choice_named(m0, m, u, v, img, w);
        lemma_same_ring(base, img, h);
        assert(names(base[0], w) && starts_at(base, w, h));
        assert(finds(base, h, rs) == finds(img, h, rs));
        assert(ring_reads(base, rs));
    }
}

proof fn lemma_choice_named(m0: Media, m: Media, u: Image, v: bool, img: Image, w: bool) -> (base: Image)
    requires
        wide(m0.may.len() as int),
        viewed(m0, u),
        names(u[0], v),
        m.may.len() == m0.may.len(),
        forall|x: Image| #[trigger] m.crash_image(x) ==> m0.crash_image(x),
        m.may[0] == m0.may[0],
        m.write(0, choice(v)).crash_image(img),
        names(img[0], w),
    ensures
        m0.crash_image(base),
        forall|x: int| 1 <= x < img.len() ==> base[x] == img[x],
        base.len() == img.len(),
        names(base[0], w),
{
    let i = if img[0][0] == code(w) {
        0int
    } else if img[0][8] == code(w) {
        8
    } else {
        16
    };
    lemma_choice_base(m0, m, u, v, img, i)
}

/// `now` has the values of `may` and those of `y`.
#[verifier::opaque]
spec fn adds(may: Seq<Set<u8>>, now: Seq<Set<u8>>, y: Seq<u8>) -> bool {
    forall|i: int, b: u8| 0 <= i < BLOCK && #[trigger] now[i].contains(b) ==> may[i].contains(b) || b == y[i]
}

/// `m` is `m3` with some of the first `k` blocks of the log written again.
spec fn mixed(m: Media, m3: Media, h: Head, bs: Seq<Blk>, k: int) -> bool {
    &&& m.may.len() == m3.may.len()
    &&& m.cur.len() == m3.may.len()
    &&& forall|x: int| 0 <= x < FRONT ==> #[trigger] m.may[x] == m3.may[x]
    &&& forall|j: int| k <= j < ring_of(m.may.len() as int) ==> #[trigger] may_at(m, h, j) == may_at(m3, h, j)
    &&& forall|j: int| 0 <= j < k ==> adds(may_at(m3, h, j), may_at(m, h, j), made(m3, h, j, #[trigger] bs[j]))
}

/// One more.
proof fn lemma_mixed(m: Media, m3: Media, h: Head, bs: Seq<Blk>, k: int, i: int)
    requires
        fits_in(m3, h),
        mixed(m, m3, h, bs, k),
        0 <= i < k <= bs.len(),
        k < ring_of(m.may.len() as int),
        m.loose.len() == m.may.len(),
        sent(m, h, bs, 0, i),
    ensures
        0 <= FRONT + place(m, h, i).p < m.may.len(),
        mixed(m.write(FRONT + place(m, h, i).p, made(m, h, i, bs[i])), m3, h, bs, k),
        sent(m.write(FRONT + place(m, h, i).p, made(m, h, i, bs[i])), h, bs, 0, i + 1),
{
    let n = ring_of(m.may.len() as int);
    let (b, y) = (FRONT + place(m, h, i).p, made(m, h, i, bs[i]));
    let w = m.write(b, y);
    lemma_spot(h.q, i, n);
    assert(w.may.len() == m.may.len());
    assert forall|j: int| 0 <= j < n && j != i implies #[trigger] may_at(w, h, j) == may_at(m, h, j) by {
        assert(h.q.go(j, n).p != h.q.go(i, n).p);
    }
    assert forall|j: int| 0 <= j < k implies adds(may_at(m3, h, j), may_at(w, h, j), made(m3, h, j, #[trigger] bs[j])) by {
        assert(adds(may_at(m3, h, j), may_at(m, h, j), made(m3, h, j, bs[j])));
        if j == i {
            reveal(adds);
            assert forall|l: int, x: u8| 0 <= l < BLOCK && #[trigger] may_at(w, h, j)[l].contains(x) implies may_at(m3, h, j)[l].contains(x) || x
                == y[l] by {
                assert(may_at(w, h, j)[l] == may_at(m, h, j)[l].insert(y[l]));
            }
        } else {
            assert(may_at(w, h, j) == may_at(m, h, j));
        }
    }
    assert forall|j: int| 0 <= j < i + 1 implies placed(w, FRONT + place(w, h, j).p, made(w, h, j, #[trigger] bs[j])) by {
        if j != i {
            assert(placed(m, FRONT + place(m, h, j).p, made(m, h, j, bs[j])));
            assert(h.q.go(j, n).p != h.q.go(i, n).p);
        }
    }
}

proof fn lemma_mixed_start(m: Media, h: Head, bs: Seq<Blk>, k: int)
    requires
        m.cur.len() == m.may.len(),
    ensures
        mixed(m, m, h, bs, k),
{
    reveal(adds);
}

/// An image is made of its front and the blocks of the ring.
proof fn lemma_ring_image(m: Media, h: Head, img: Image)
    requires
        fits_in(m, h),
        img.len() == m.may.len(),
        forall|x: int| 0 <= x < FRONT ==> block_image(m.may[x], #[trigger] img[x]),
        forall|j: int| 0 <= j < ring_of(m.may.len() as int) ==> block_image(may_at(m, h, j), #[trigger] block_at(img, h, j)),
    ensures
        m.crash_image(img),
{
    let n = ring_of(m.may.len() as int);
    assert forall|x: int| 0 <= x < img.len() implies block_image(m.may[x], #[trigger] img[x]) by {
        if x >= FRONT {
            let j = lemma_onto(h.q, n, x - FRONT);
            assert(block_image(may_at(m, h, j), block_at(img, h, j)));
        }
    }
}

proof fn lemma_image_at(m: Media, h: Head, img: Image, j: int)
    requires
        fits_in(m, h),
        m.crash_image(img),
        0 <= j < ring_of(m.may.len() as int),
    ensures
        block_image(may_at(m, h, j), block_at(img, h, j)),
{
    lemma_spot(h.q, j, ring_of(m.may.len() as int));
    let x = FRONT + place(m, h, j).p;
    assert(block_image(m.may[x], img[x]));
}

/// Another block `j` of the log in `u`.
spec fn swap(u: Image, h: Head, j: int, x: Seq<u8>) -> Image {
    u.update(FRONT + spot(u, h, j).p, x)
}

proof fn lemma_swap(m: Media, h: Head, u: Image, j: int, x: Seq<u8>)
    requires
        fits_in(m, h),
        m.crash_image(u),
        0 <= j < ring_of(m.may.len() as int),
        block_image(may_at(m, h, j), x),
    ensures
        m.crash_image(swap(u, h, j, x)),
        swap(u, h, j, x).len() == u.len(),
        block_at(swap(u, h, j, x), h, j) == x,
        forall|k: int| 0 <= k < ring_of(m.may.len() as int) && k != j ==> #[trigger] block_at(swap(u, h, j, x), h, k) == block_at(u, h, k),
{
    let n = ring_of(m.may.len() as int);
    let w = swap(u, h, j, x);
    lemma_spot(h.q, j, n);
    assert forall|k: int| 0 <= k < n && k != j implies #[trigger] block_at(w, h, k) == block_at(u, h, k) by {
        assert(h.q.go(k, n).p != h.q.go(j, n).p);
    }
    assert forall|b: int| 0 <= b < w.len() implies block_image(m.may[b], #[trigger] w[b]) by {
        assert(block_image(m.may[b], u[b]));
    }
}

/// If every image can be read, then of a block that was read every crash leaves bytes of what was read or old ones: another byte of the same phase would make, with
/// the others, a block that no one wrote. Here it matters that two contents differ in four bytes of a class.
proof fn lemma_byte_known(m: Media, h: Head, u: Image, bs: Seq<Blk>, j: int, i: int, b: u8)
    requires
        fits_in(m, h),
        forall|img: Image| #[trigger] m.crash_image(img) ==> sound(img, h),
        m.crash_image(u),
        runs(u, h, bs),
        0 <= j < bs.len(),
        0 <= i < BLOCK,
        may_at(m, h, j)[i].contains(b),
    ensures
        b == made(m, h, j, bs[j])[i] || !marked(b, place(m, h, j).t),
{
    let x = block_at(u, h, j).update(i, b);
    lemma_image_at(m, h, u, j);
    assert(block_image(may_at(m, h, j), x));
    lemma_swap(m, h, u, j, x);
    let w = swap(u, h, j, x);
    let ds = choose|ds: Seq<Blk>| aims(w, h, ds);
    assert(like(u, w, h, j + 1, j, i));
    assert forall|k: int| 0 <= k < j + 1 implies seen(u, h, k, h.g, #[trigger] bs[k]) by {}
    lemma_reach(u, w, h, bs, ds, j + 1, j, i);
    assert(ds[j] == bs[j]);
    assert(meant(w, h, j, h.g, ds[j]));
    assert(over(x, text(place(m, h, j).p as int, h.g, bs[j]), place(m, h, j).t)) by {
        reveal(meant);
    }
    assert(x[i] == b);
}

proof fn lemma_block_known(m: Media, h: Head, u: Image, bs: Seq<Blk>, j: int)
    requires
        fits_in(m, h),
        forall|img: Image| #[trigger] m.crash_image(img) ==> sound(img, h),
        m.crash_image(u),
        runs(u, h, bs),
        0 <= j < bs.len(),
    ensures
        tame(may_at(m, h, j), text(place(m, h, j).p as int, h.g, bs[j]), place(m, h, j).t),
{
    reveal(tame);
    let c = text(place(m, h, j).p as int, h.g, bs[j]);
    let t = place(m, h, j).t;
    assert forall|i: int, b: u8| 0 <= i < BLOCK && #[trigger] may_at(m, h, j)[i].contains(b) implies b == enc(c, t)[i] || !marked(b, t) by {
        lemma_byte_known(m, h, u, bs, j, i, b);
    }
}

/// Block `j` of an image while the log is written again was meant as before.
proof fn lemma_again_meant(m: Media, m3: Media, h: Head, u: Image, bs: Seq<Blk>, k: int, img: Image, j: int)
    requires
        fits_in(m3, h),
        told_sound(m3, h),
        m3.crash_image(u),
        runs(u, h, bs),
        0 <= j < k <= bs.len(),
        mixed(m, m3, h, bs, k),
        m.crash_image(img),
    ensures
        meant(img, h, j, h.g, bs[j]),
{
    let c = text(place(m, h, j).p as int, h.g, bs[j]);
    let t = place(m, h, j).t;
    lemma_block_known(m3, h, u, bs, j);
    assert(adds(may_at(m3, h, j), may_at(m, h, j), made(m3, h, j, bs[j])));
    assert(tame(may_at(m, h, j), c, t)) by {
        reveal(adds);
        reveal(tame);
    }
    lemma_image_at(m, h, img, j);
    lemma_tame(may_at(m, h, j), c, t, block_at(img, h, j));
    assert(bs[j].data.len() <= LOAD) by {
        assert(seen(u, h, j, h.g, bs[j]));
        reveal(seen);
    }
    reveal(meant);
}

spec fn told_sound(m: Media, h: Head) -> bool {
    forall|img: Image| #[trigger] m.crash_image(img) ==> sound(img, h)
}

/// `img` with the first `k` blocks of the log as `u` has them.
spec fn patch(img: Image, u: Image, h: Head, k: int) -> Image {
    Seq::new(img.len(), |x: int| if exists|j: int| 0 <= j < k && #[trigger] h.q.go(j, ring_of(img.len() as int)).p + FRONT == x { u[x] } else { img[x] })
}

proof fn lemma_patch(m: Media, m3: Media, h: Head, u: Image, bs: Seq<Blk>, k: int, img: Image)
    requires
        fits_in(m3, h),
        m3.crash_image(u),
        0 <= k < ring_of(m3.may.len() as int),
        mixed(m, m3, h, bs, k),
        m.crash_image(img),
    ensures
        m3.crash_image(patch(img, u, h, k)),
        patch(img, u, h, k).len() == img.len(),
        forall|j: int| 0 <= j < k ==> #[trigger] block_at(patch(img, u, h, k), h, j) == block_at(u, h, j),
        forall|j: int| k <= j < ring_of(m3.may.len() as int) ==> #[trigger] block_at(patch(img, u, h, k), h, j) == block_at(img, h, j),
{
    let n = ring_of(m3.may.len() as int);
    let base = patch(img, u, h, k);
    assert forall|j: int| 0 <= j < k implies #[trigger] block_at(base, h, j) == block_at(u, h, j) by {
        lemma_spot(h.q, j, n);
        assert(h.q.go(j, n).p + FRONT == FRONT + spot(base, h, j).p);
    }
    assert forall|j: int| k <= j < n implies #[trigger] block_at(base, h, j) == block_at(img, h, j) by {
        lemma_spot(h.q, j, n);
        let x = FRONT + spot(base, h, j).p;
        assert(!exists|i: int| 0 <= i < k && #[trigger] h.q.go(i, n).p + FRONT == x);
    }
    assert forall|x: int| 0 <= x < FRONT implies block_image(m3.may[x], #[trigger] base[x]) by {
        assert(m.may[x] == m3.may[x]);
        assert(block_image(m.may[x], img[x]));
        assert(!exists|i: int| 0 <= i < k && #[trigger] h.q.go(i, n).p + FRONT == x);
    }
    assert forall|j: int| 0 <= j < n implies block_image(may_at(m3, h, j), #[trigger] block_at(base, h, j)) by {
        if j < k {
            lemma_image_at(m3, h, u, j);
        } else {
            lemma_image_at(m, h, img, j);
            assert(may_at(m, h, j) == may_at(m3, h, j));
        }
    }
    lemma_ring_image(m3, h, base);
}

/// While the log is written again, what a crash leaves is read as something that could be read before.
proof fn lemma_again_run(m: Media, m3: Media, h: Head, u: Image, bs: Seq<Blk>, k: int, img: Image, ds: Seq<Blk>, r: Seq<Blk>) -> (base: Image)
    requires
        fits_in(m3, h),
        told_sound(m3, h),
        m3.crash_image(u),
        runs(u, h, bs),
        0 <= k <= bs.len(),
        mixed(m, m3, h, bs, k),
        m.crash_image(img),
        aims(img, h, ds),
        k <= ds.len(),
        forall|j: int| 0 <= j < k ==> #[trigger] ds[j] == bs[j],
        runs(img, h, r),
    ensures
        m3.crash_image(base),
        runs(base, h, r),
{
    let i = r.len() as int;
    lemma_prefix(img, h, r, ds);
    if i >= k {
        let base = patch(img, u, h, k);
        lemma_patch(m, m3, h, u, bs, k, img);
        assert forall|j: int| 0 <= j < r.len() implies seen(base, h, j, h.g, #[trigger] r[j]) by {
            if j < k {
                assert(block_at(base, h, j) == block_at(u, h, j));
                lemma_block_only(base, u, h, j);
                assert(r[j] == ds[j]);
                assert(seen(u, h, j, h.g, bs[j]));
            } else {
                assert(block_at(base, h, j) == block_at(img, h, j));
                lemma_block_only(base, img, h, j);
                assert(seen(img, h, j, h.g, r[j]));
            }
        }
        assert(block_at(base, h, i) == block_at(img, h, i));
        lemma_block_only(base, img, h, i);
        base
    } else {
        // the block did not land whole, and what did not land was there before
        let t = spot(img, h, i).t;
        let x = block_at(img, h, i);
        lemma_again_meant(m, m3, h, u, bs, k, img, i);
        if !torn(x, t) {
            lemma_no_end(img, h, i, bs[i]);
        }
        let b = choose|b: int| 0 <= b < x.len() && !marked(#[trigger] x[b], t);
        lemma_image_at(m, h, img, i);
        lemma_image_at(m3, h, u, i);
        let y = block_at(u, h, i).update(b, x[b]);
        assert(may_at(m3, h, i)[b].contains(x[b])) by {
            reveal(adds);
            assert(adds(may_at(m3, h, i), may_at(m, h, i), made(m3, h, i, bs[i])));
            assert(may_at(m, h, i)[b].contains(x[b]));
            lemma_enc(text(place(m3, h, i).p as int, h.g, bs[i]), place(m3, h, i).t);
        }
        assert(block_image(may_at(m3, h, i), y));
        lemma_swap(m3, h, u, i, y);
        let base = swap(u, h, i, y);
        assert(torn(y, t)) by {
            assert(!marked(y[b], t));
        }
        assert forall|j: int| 0 <= j < r.len() implies seen(base, h, j, h.g, #[trigger] r[j]) by {
            assert(block_at(base, h, j) == block_at(u, h, j));
            lemma_block_only(base, u, h, j);
            assert(r[j] == ds[j]);
            assert(seen(u, h, j, h.g, bs[j]));
        }
        base
    }
}

/// So recovery finds what it could.
proof fn lemma_again(m: Media, m3: Media, m0: Media, h: Head, u: Image, bs: Seq<Blk>, k: int, img: Image)
    requires
        fits_in(m3, h),
        told(m3, m0, h),
        m3.crash_image(u),
        runs(u, h, bs),
        0 <= k <= bs.len(),
        mixed(m, m3, h, bs, k),
        m.crash_image(img),
    ensures
        tells_of(img, m0, h),
{
    assert(told_sound(m3, h)) by {
        assert forall|x: Image| #[trigger] m3.crash_image(x) implies sound(x, h) by {
            assert(tells_of(x, m0, h));
        }
    }
    lemma_patch(m, m3, h, u, bs, k, img);
    let base = patch(img, u, h, k);
    assert(tells_of(base, m0, h));
    let ds = choose|ds: Seq<Blk>| aims(base, h, ds);
    assert forall|j: int| 0 <= j < k implies seen(base, h, j, h.g, #[trigger] bs[j]) by {
        assert(block_at(base, h, j) == block_at(u, h, j));
        lemma_block_only(base, u, h, j);
        assert(seen(u, h, j, h.g, bs[j]));
    }
    lemma_reach(base, base, h, bs, ds, k, -1, 0);
    assert(aims(img, h, ds)) by {
        assert forall|j: int| 0 <= j < ds.len() implies meant(img, h, j, h.g, #[trigger] ds[j]) by {
            if j < k {
                lemma_again_meant(m, m3, h, u, bs, k, img, j);
            } else {
                assert(block_at(base, h, j) == block_at(img, h, j));
                lemma_block_only(base, img, h, j);
                assert(meant(base, h, j, h.g, ds[j]));
            }
        }
        let j = ds.len() as int;
        let b = choose|b: Blk| meant(base, h, j, next(h.g), b);
        assert(block_at(base, h, j) == block_at(img, h, j));
        lemma_block_only(base, img, h, j);
        assert(meant(img, h, j, next(h.g), b));
    }
    assert forall|r: Seq<Blk>| #[trigger] runs(img, h, r) implies tells(loads(kept(r))) by {
        let x = lemma_again_run(m, m3, h, u, bs, k, img, ds, r);
        assert(tells_of(x, m0, h));
        assert(runs(x, h, r));
    }
    assert forall|rs: Records| #[trigger] finds(img, h, rs) implies ring_could(m0, rs) by {
        let r = choose|r: Seq<Blk>| #[trigger] runs(img, h, r) && stores(loads(kept(r)), rs) && rs.len() > 0;
        let x = lemma_again_run(m, m3, h, u, bs, k, img, ds, r);
        assert(tells_of(x, m0, h));
        assert(finds(x, h, rs));
    }
}

/// While the block behind the log is made one that did not land: `img` with that block as it could be before.
proof fn lemma_cap_base(m: Media, h: Head, k: int, z: Seq<u8>, img: Image) -> (base: Image)
    requires
        m.wf(),
        fits_in(m, h),
        0 <= k < ring_of(m.may.len() as int),
        aged(z, place(m, h, k).t),
        m.write(FRONT + place(m, h, k).p, z).crash_image(img),
    ensures
        m.crash_image(base),
        base.len() == img.len(),
        forall|j: int| 0 <= j < ring_of(m.may.len() as int) && j != k ==> #[trigger] block_at(base, h, j) == block_at(img, h, j),
        block_at(base, h, k).len() == BLOCK,
        block_at(img, h, k).len() == BLOCK,
        forall|i: int| 0 <= i < BLOCK && marked(#[trigger] block_at(img, h, k)[i], place(m, h, k).t) ==> block_at(base, h, k)[i] == block_at(img, h, k)[i],
{
    let n = ring_of(m.may.len() as int);
    let b = FRONT + place(m, h, k).p;
    let w = m.write(b, z);
    lemma_spot(h.q, k, n);
    assert(block_image(w.may[b], img[b]));
    let x = Seq::new(BLOCK as nat, |i: int| if m.may[b][i].contains(img[b][i]) { img[b][i] } else { m.cur[b][i] });
    let base = img.update(b, x);
    assert forall|i: int| 0 <= i < BLOCK && marked(#[trigger] img[b][i], place(m, h, k).t) implies x[i] == img[b][i] by {
        assert(w.may[b][i] == m.may[b][i].insert(z[i]));
        assert(w.may[b][i].contains(img[b][i]));
        assert(!marked(z[i], place(m, h, k).t));
    }
    assert forall|c: int| 0 <= c < base.len() implies block_image(m.may[c], #[trigger] base[c]) by {
        if c != b {
            assert(block_image(w.may[c], img[c]));
        } else {
            assert forall|i: int| 0 <= i < BLOCK implies (#[trigger] m.may[b][i]).contains(x[i]) by {
                assert(m.may[b][i].contains(m.cur[b][i]));
            }
        }
    }
    assert forall|j: int| 0 <= j < n && j != k implies #[trigger] block_at(base, h, j) == block_at(img, h, j) by {
        assert(h.q.go(j, n).p != h.q.go(k, n).p);
    }
    base
}

/// The block at `k` of `img` has less of the right phase than that of `base`, and the same.
proof fn lemma_less(img: Image, base: Image, h: Head, k: int, g: u32, b: Blk)
    requires
        base.len() == img.len(),
        block_at(img, h, k).len() == BLOCK,
        block_at(base, h, k).len() == BLOCK,
        forall|i: int| 0 <= i < BLOCK && marked(#[trigger] block_at(img, h, k)[i], spot(img, h, k).t) ==> block_at(base, h, k)[i] == block_at(img, h, k)[i],
    ensures
        meant(base, h, k, g, b) ==> meant(img, h, k, g, b),
        meant(base, h, k, g, b) && seen(img, h, k, g, b) ==> seen(base, h, k, g, b),
{
    reveal(meant);
    reveal(seen);
    let t = spot(img, h, k).t;
    let (x, y) = (block_at(img, h, k), block_at(base, h, k));
    let c = text(spot(img, h, k).p as int, g, b);
    if meant(base, h, k, g, b) {
        assert forall|i: int| 0 <= i < BLOCK implies #[trigger] x[i] == enc(c, t)[i] || !marked(x[i], t) by {
            if marked(x[i], t) {
                assert(y[i] == enc(c, t)[i] || !marked(y[i], t));
            }
        }
        if seen(img, h, k, g, b) {
            let (p, q) = choose|p: int, q: int| #[trigger] bare2(x, t, p, q);
            assert(bare2(y, t, p, q)) by {
                assert forall|i: int| 0 <= i < y.len() && !(p <= i < p + 4) && !(q <= i < q + 4) implies marked(#[trigger] y[i], t) by {
                    assert(marked(x[i], t));
                }
            }
        }
    }
}

proof fn lemma_cap(m: Media, m0: Media, h: Head, cs: Seq<Blk>, rs: Records, z: Seq<u8>, img: Image)
    requires
        m.wf(),
        fits_in(m, h),
        told(m, m0, h),
        lies(m, h, cs, cs.len() as int),
        kept(cs) == cs,
        stores(loads(cs), rs),
        rs.len() > 0,
        ring_could(m0, rs),
        aged(z, place(m, h, cs.len() as int).t),
        m.write(FRONT + place(m, h, cs.len() as int).p, z).crash_image(img),
    ensures
        tells_of(img, m0, h),
{
    let k = cs.len() as int;
    let base = lemma_cap_base(m, h, k, z, img);
    assert(tells_of(base, m0, h));
    let ds = choose|ds: Seq<Blk>| aims(base, h, ds);
    assert forall|j: int| 0 <= j < k implies seen(base, h, j, h.g, #[trigger] cs[j]) && !ends(base, h, j) by {
        lemma_durable(m, h, cs, base, j);
    }
    lemma_reach(base, base, h, cs, ds, k, -1, 0);
    assert(aims(img, h, ds)) by {
        assert forall|j: int| 0 <= j < ds.len() implies meant(img, h, j, h.g, #[trigger] ds[j]) by {
            assert(meant(base, h, j, h.g, ds[j]));
            if j == k {
                lemma_less(img, base, h, k, h.g, ds[j]);
            } else {
                assert(block_at(base, h, j) == block_at(img, h, j));
                lemma_block_only(base, img, h, j);
            }
        }
        let j = ds.len() as int;
        let b = choose|b: Blk| meant(base, h, j, next(h.g), b);
        if j == k {
            lemma_less(img, base, h, k, next(h.g), b);
        } else {
            assert(block_at(base, h, j) == block_at(img, h, j));
            lemma_block_only(base, img, h, j);
        }
        assert(meant(img, h, j, next(h.g), b));
    }
    assert forall|r: Seq<Blk>| #[trigger] runs(img, h, r) implies r == cs || runs(base, h, r) by {
        lemma_prefix(img, h, r, ds);
        let i = r.len() as int;
        if i < k {
            assert(seen(base, h, i, h.g, cs[i]));
            assert(!ends(base, h, i));
            assert(block_at(base, h, i) == block_at(img, h, i));
            lemma_block_only(base, img, h, i);
        } else if i == k {
            assert(r =~= cs);
        } else {
            assert forall|j: int| 0 <= j < r.len() implies seen(base, h, j, h.g, #[trigger] r[j]) by {
                assert(seen(img, h, j, h.g, r[j]));
                if j == k {
                    assert(meant(base, h, j, h.g, ds[j]));
                    lemma_less(img, base, h, k, h.g, r[j]);
                } else {
                    assert(block_at(base, h, j) == block_at(img, h, j));
                    lemma_block_only(base, img, h, j);
                }
            }
            assert(block_at(base, h, i) == block_at(img, h, i));
            lemma_block_only(base, img, h, i);
        }
    }
    assert forall|r: Records| #[trigger] finds(img, h, r) implies ring_could(m0, r) by {
        let b = choose|b: Seq<Blk>| #[trigger] runs(img, h, b) && stores(loads(kept(b)), r) && r.len() > 0;
        if b == cs {
            lemma_one_reading(loads(cs), r, rs);
        } else {
            assert(finds(base, h, r));
        }
    }
}

/// A durable block is read, and the log does not end there.
proof fn lemma_durable(m: Media, h: Head, cs: Seq<Blk>, img: Image, j: int)
    requires
        fits_in(m, h),
        lies(m, h, cs, cs.len() as int),
        m.crash_image(img),
        0 <= j < cs.len(),
    ensures
        seen(img, h, j, h.g, cs[j]),
        !ends(img, h, j),
{
    let q = place(m, h, j);
    let c = text(q.p as int, h.g, cs[j]);
    lemma_image_at(m, h, img, j);
    assert(fixed(may_at(m, h, j), made(m, h, j, cs[j])));
    lemma_fixed(may_at(m, h, j), made(m, h, j, cs[j]), block_at(img, h, j));
    lemma_text(q.p as int, h.g, cs[j]);
    lemma_clear(c, q.t);
    assert(meant(img, h, j, h.g, cs[j])) by {
        reveal(meant);
    }
    lemma_no_end(img, h, j, cs[j]);
}

// --- reading the log ---

/// What is known of what was read: recovery was sure to succeed, or the device does not lie.
spec fn trusty(d: DiskState, m: Media) -> bool {
    ring_sure(m) || !d.faulty
}

/// Reads block `b`, once: `u` gets what the medium showed.
fn peek<D: Disk>(part: Part, dev: &D, b: u64, Ghost(u): Ghost<Image>) -> (r: Result<(Vec<u8>, Ghost<Seq<u8>>), IoError>)
    requires
        part.ready(dev@),
        b < part.n,
        viewed(part.on(dev@), u),
    ensures
        r matches Ok((got, x)) ==> {
            &&& got@.len() == BLOCK
            &&& x@.len() == BLOCK
            &&& near(x@, got@)
            &&& !dev@.faulty ==> got@ == x@
            &&& viewed(part.on(dev@), u.update(b as int, x@))
        },
        r is Err ==> dev@.faulty,
{
    let got = part.read(dev, b)?;
    proof {
        part.lemma_wf(dev@);
    }
    let ghost x = lemma_read(part.on(dev@), b as int, dev@.faulty, got@);
    Ok((got, Ghost(x)))
}

/// The slot that two of the three copies name.
fn vote(got: &Vec<u8>) -> (r: Option<bool>)
    requires
        got@.len() == BLOCK,
    ensures
        forall|x: Seq<u8>| #[trigger] near(x, got@) ==> (r matches Some(v) ==> names(x, v)),
        r is None ==> !elects(got@),
{
    let (a, b, c) = (got[0], got[8], got[16]);
    let ghost g = got@;
    assert(copy(0) == 0 && copy(1) == 8 && copy(2) == 16);
    let r = if a == b && (a == 0x55 || a == 0xaa) {
        Some(a == 0xaa)
    } else if a == c && (a == 0x55 || a == 0xaa) {
        Some(a == 0xaa)
    } else if b == c && (b == 0x55 || b == 0xaa) {
        Some(b == 0xaa)
    } else {
        proof {
            if elects(g) {
                assert(g[copy(0)] == code(false) || g[copy(0)] == code(true));
                assert(g[copy(1)] == code(false) || g[copy(1)] == code(true));
                assert(g[copy(2)] == code(false) || g[copy(2)] == code(true));
            }
        }
        None
    };
    assert forall|x: Seq<u8>| #[trigger] near(x, g) implies (r matches Some(v) ==> names(x, v)) by {
        let k = choose|k: int| #[trigger] near_at(x, g, k);
        assert(!(k <= 0 < k + 4) ==> g[0] == x[0]);
        assert(!(k <= 8 < k + 4) ==> g[8] == x[8]);
        assert(!(k <= 16 < k + 4) ==> g[16] == x[16]);
    }
    r
}

fn same_bytes(a: &Vec<u8>, b: &Vec<u8>) -> (r: bool)
    requires
        a@.len() == b@.len(),
    ensures
        r == (a@ == b@),
{
    let mut i: usize = 0;
    while i < a.len()
        invariant
            i <= a@.len(),
            a@.len() == b@.len(),
            forall|j: int| 0 <= j < i ==> a@[j] == b@[j],
        decreases a@.len() - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    assert(a@ =~= b@);
    true
}

/// The head that a slot names; only one that is whole and as it was written.
fn read_slot(got: &Vec<u8>, n: u64) -> (r: Option<Head>)
    requires
        got@.len() == BLOCK,
        3 <= n <= u32::MAX,
    ensures
        r matches Some(h) ==> h.q.p < n && got@ == slot(h),
        r is None ==> forall|h: Head| #[trigger] near(slot(h), got@) && h.q.p < n ==> got@ != slot(h),
        forall|h: Head| #[trigger] near(slot(h), got@) && h.q.p < n ==> (r matches Some(k) ==> h == k),
{
    let ghost g = got@;
    proof {
        assert forall|h: Head| h.q.p < n implies #[trigger] over(slot(h), slot_text(h), false) && slot_text(h).len() == TEXT by {
            lemma_text(h.q.p as int, h.g, Blk { data: sign(h.q.t), last: true });
            lemma_clear(slot_text(h), false);
        }
    }
    let c = match decode(got.as_slice(), false) {
        Read::Whole(c) => c,
        _ => {
            assert forall|h: Head| #[trigger] near(slot(h), g) && h.q.p < n implies g != slot(h) by {
                assert(over(slot(h), slot_text(h), false));
            }
            return None;
        },
    };
    assert forall|h: Head| #[trigger] near(slot(h), g) && h.q.p < n implies c@ == slot_text(h) by {
        assert(over(slot(h), slot_text(h), false));
    }
    let y = encode_block(c.as_slice(), false);
    if !same_bytes(&y, got) {
        return None;
    }
    let (p, g4, d, last) = match parse(&c) {
        Some(x) => x,
        None => {
            assert forall|h: Head| #[trigger] near(slot(h), g) && h.q.p < n implies g != slot(h) by {
                assert(c@ == text(h.q.p as int, h.g, Blk { data: sign(h.q.t), last: true }));
            }
            return None;
        },
    };
    let ghost b = Blk { data: d@, last };
    let t = d.len() == 9 && d[8] == 1;
    let h = Head { q: Spot { p: p as u64, t }, g: g4 };
    proof {
        assert forall|k: Head| #[trigger] near(slot(k), g) && k.q.p < n implies k == h && last && d@ == sign(t) by {
            let x = Blk { data: sign(k.q.t), last: true };
            assert(c@ == text(k.q.p as int, k.g, x));
            lemma_text_inj(p as int, g4, b, k.q.p as int, k.g, x);
            assert(d@[8] == sign(k.q.t)[8]);
        }
    }
    if !last || p as u64 >= n || !is_sign(&d, t) {
        return None;
    }
    Some(h)
}

fn is_sign(d: &Vec<u8>, t: bool) -> (r: bool)
    ensures
        r == (d@ == sign(t)),
{
    if d.len() != 9 {
        return false;
    }
    let r = d[0] == 118 && d[1] == 100 && d[2] == 98 && d[3] == 114 && d[4] == 105 && d[5] == 110 && d[6] == 103 && d[7] == 49 && d[8] == (if t {
        1
    } else {
        0
    });
    proof {
        let s = sign(t);
        if r {
            assert forall|i: int| 0 <= i < 9 implies d@[i] == s[i] by {
                assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5 || i == 6 || i == 7 || i == 8);
            }
            assert(d@ =~= s);
        }
        if d@ == s {
            assert(s[0] == 118 && s[1] == 100 && s[2] == 98 && s[3] == 114 && s[4] == 105 && s[5] == 110 && s[6] == 103 && s[7] == 49);
        }
    }
    r
}

/// Finds which slot counts and what it names.
fn find_head<D: Disk>(part: Part, dev: &D) -> (r: Result<(bool, Head, Ghost<Image>), WalError>)
    requires
        part.ready(dev@),
        wide(part.n as int),
    ensures
        r matches Ok((v, h, u)) ==> {
            &&& h.q.p < ring_of(part.n as int)
            &&& viewed(part.on(dev@), u@)
            &&& trusty(dev@, part.on(dev@)) ==> names(u@[0], v) && starts_at(u@, v, h)
        },
        r matches Err(e) ==> {
            &&& !(e is Full)
            &&& e is Io ==> dev@.faulty
            &&& e is Corrupt ==> dev@.faulty || !ring_sure(part.on(dev@))
        },
{
    let ghost m = part.on(dev@);
    let ghost u0 = m.cur;
    proof {
        part.lemma_wf(dev@);
        lemma_cur_image(m);
        assert(viewed(m, u0));
    }
    let (got, Ghost(x)) = match peek(part, dev, 0, Ghost(u0)) {
        Ok(r) => r,
        Err(_) => return Err(WalError::Io),
    };
    let ghost u1 = u0.update(0, x);
    let v = match vote(&got) {
        Some(v) => v,
        None => {
            proof {
                if ring_sure(m) {
                    assert(m.crash_image(u1));
                    assert(ring_good(u1));
                }
            }
            return Err(WalError::Corrupt);
        },
    };
    let b = slot_exec(v);
    let (got, Ghost(y)) = match peek(part, dev, b, Ghost(u1)) {
        Ok(r) => r,
        Err(_) => return Err(WalError::Io),
    };
    let ghost u2 = u1.update(b as int, y);
    let ghost sure = ring_sure(m);
    let ghost k = choose|k: Head| #[trigger] starts_at(u2, v, k) && sound(u2, k);
    proof {
        assert(m.crash_image(u2));
        assert(u2[0] == x);
        if sure {
            assert(ring_good(u2));
            assert(names(u2[0], v));
            assert(starts_at(u2, v, k));
            assert(y == slot(k));
        }
    }
    match read_slot(&got, part.n - FRONT) {
        Some(h) => {
            proof {
                if sure {
                    assert(near(slot(k), got@));
                }
            }
            Ok((v, h, Ghost(u2)))
        },
        None => {
            proof {
                if sure && !dev@.faulty {
                    assert(near(slot(k), got@));
                }
            }
            Err(WalError::Corrupt)
        },
    }
}

/// What the next block to be read was meant as, if recovery is sure to succeed: one more of the log, or the first of a later one.
proof fn lemma_next_block(m: Media, u: Image, v: bool, h: Head, bs: Seq<Blk>) -> (r: (u32, Blk))
    requires
        wide(m.may.len() as int),
        ring_sure(m),
        viewed(m, u),
        names(u[0], v),
        starts_at(u, v, h),
        bs.len() <= cap_of(m.may.len() as int),
        forall|j: int| 0 <= j < bs.len() ==> seen(u, h, j, h.g, #[trigger] bs[j]),
    ensures
        meant(u, h, bs.len() as int, r.0, r.1),
        r.0 == h.g || r.0 == next(h.g),
        r.0 == h.g ==> bs.len() < cap_of(m.may.len() as int),
{
    let n = bs.len() as int;
    assert(m.crash_image(u));
    assert(ring_good(u));
    let k = choose|k: Head| #[trigger] starts_at(u, v, k) && sound(u, k);
    lemma_slot_inj(h, k);
    let ds = choose|ds: Seq<Blk>| aims(u, h, ds);
    lemma_reach(u, u, h, bs, ds, n, -1, 0);
    if n < ds.len() {
        assert(meant(u, h, n, h.g, ds[n]));
        (h.g, ds[n])
    } else {
        (next(h.g), choose|b: Blk| meant(u, h, n, next(h.g), b))
    }
}

/// What a block read says of the log.
enum Step {
    /// One more block: its bytes, and whether a commit ends with it.
    More(Vec<u8>, bool),
    End,
    Bad,
}

/// Reads one block of the log. `c` is what was meant there, if that is known (`sure`).
fn judge(got: &Vec<u8>, q: Spot, g: u32, Ghost(x): Ghost<Seq<u8>>, Ghost(sure): Ghost<bool>, Ghost(c): Ghost<(u32, Blk)>) -> (r: Step)
    requires
        got@.len() == BLOCK,
        near(x, got@),
        q.p <= u32::MAX,
        sure ==> c.1.data.len() <= LOAD && over(x, text(q.p as int, c.0, c.1), q.t) && (c.0 == g || c.0 == next(g)),
    ensures
        r matches Step::More(d, last) ==> {
            let b = Blk { data: d@, last };
            &&& d@.len() <= LOAD
            &&& sure || got@ == x ==> shown(x, text(q.p as int, g, b), q.t)
            &&& sure ==> c == (g, b)
        },
        r is End ==> sure || got@ == x ==> torn(x, q.t) || exists|b: Blk| b.data.len() <= LOAD && shown(x, #[trigger] text(q.p as int, next(g), b), q.t),
        r is Bad ==> !sure || got@ != x,
{
    let ghost y = text(q.p as int, c.0, c.1);
    proof {
        if sure {
            lemma_text(q.p as int, c.0, c.1);
        }
        lemma_next(g);
    }
    match decode(got.as_slice(), q.t) {
        Read::Torn => Step::End,
        Read::Damaged => Step::Bad,
        Read::Whole(w) => {
            proof {
                lemma_says(got@, w@, q.t);
                if sure {
                    assert(w@ == y);
                }
            }
            match parse(&w) {
                None => Step::Bad,
                Some((p, f, d, last)) => {
                    let ghost b = Blk { data: d@, last };
                    proof {
                        if sure {
                            lemma_text_inj(p as int, f, b, q.p as int, c.0, c.1);
                        }
                    }
                    if p as u64 != q.p {
                        Step::Bad
                    } else if f == g {
                        Step::More(d, last)
                    } else if f == next_exec(g) {
                        proof {
                            if sure || got@ == x {
                                assert(shown(x, text(q.p as int, next(g), b), q.t));
                            }
                        }
                        Step::End
                    } else {
                        Step::Bad
                    }
                },
            }
        },
    }
}

/// The log as it was read, up to the last commit: the blocks' bytes, and which end one.
struct Found {
    loads: Vec<Vec<u8>>,
    lasts: Vec<bool>,
    /// One way to read the device, and all the blocks read.
    u: Ghost<Image>,
    bs: Ghost<Seq<Blk>>,
}

/// Block `j` of what was found is `b`.
spec fn is_blk(f: Found, j: int, b: Blk) -> bool {
    f.loads@[j]@ == b.data && f.lasts@[j] == b.last && b.data.len() <= LOAD
}

spec fn found_all(f: Found, bs: Seq<Blk>) -> bool {
    &&& f.loads@.len() == bs.len()
    &&& f.lasts@.len() == bs.len()
    &&& forall|j: int| 0 <= j < bs.len() ==> is_blk(f, j, #[trigger] bs[j])
}

proof fn lemma_seen_more(u: Image, h: Head, bs: Seq<Blk>, x: Seq<u8>)
    requires
        wide(u.len() as int),
        h.q.p < ring_of(u.len() as int),
        bs.len() < ring_of(u.len() as int),
    ensures
        block_at(swap(u, h, bs.len() as int, x), h, bs.len() as int) == x,
        forall|j: int, g: u32, b: Blk| 0 <= j < bs.len() && #[trigger] seen(u, h, j, g, b) ==> seen(swap(u, h, bs.len() as int, x), h, j, g, b),
        forall|c: int| 0 <= c < FRONT ==> #[trigger] swap(u, h, bs.len() as int, x)[c] == u[c],
{
    let (k, n) = (bs.len() as int, ring_of(u.len() as int));
    let w = swap(u, h, k, x);
    lemma_spot(h.q, k, n);
    assert forall|j: int, g: u32, b: Blk| 0 <= j < k && #[trigger] seen(u, h, j, g, b) implies seen(w, h, j, g, b) by {
        assert(h.q.go(j, n).p != h.q.go(k, n).p);
        assert(block_at(w, h, j) == block_at(u, h, j));
        lemma_block_only(u, w, h, j);
    }
}

/// Reads the log that starts at `h`.
fn read_log<D: Disk>(part: Part, dev: &D, Ghost(v): Ghost<bool>, h: Head, Ghost(u0): Ghost<Image>) -> (r: Result<Found, WalError>)
    requires
        part.ready(dev@),
        wide(part.n as int),
        h.q.p < ring_of(part.n as int),
        viewed(part.on(dev@), u0),
        trusty(dev@, part.on(dev@)) ==> names(u0[0], v) && starts_at(u0, v, h),
    ensures
        r matches Ok(f) ==> {
            &&& f.bs@.len() <= cap_of(part.n as int)
            &&& found_all(f, kept(f.bs@))
            &&& viewed(part.on(dev@), f.u@)
            &&& trusty(dev@, part.on(dev@)) ==> names(f.u@[0], v) && starts_at(f.u@, v, h) && runs(f.u@, h, f.bs@)
        },
        r matches Err(e) ==> {
            &&& !(e is Full)
            &&& e is Io ==> dev@.faulty
            &&& e is Corrupt ==> dev@.faulty || !ring_sure(part.on(dev@))
        },
{
    let ghost m = part.on(dev@);
    let ghost sure = ring_sure(m);
    let ghost known = trusty(dev@, m);
    let n = part.n - FRONT;
    let cap = part.n / 2 - part.n / 2 / 1361 - 3;
    let mut f = Found { loads: Vec::new(), lasts: Vec::new(), u: Ghost(u0), bs: Ghost(Seq::empty()) };
    let mut keep: usize = 0;
    let mut j: u64 = 0;
    proof {
        part.lemma_wf(dev@);
    }
    loop
        invariant
            part.ready(dev@),
            wide(part.n as int),
            m == part.on(dev@),
            m.may.len() == part.n,
            sure == ring_sure(m),
            known == trusty(dev@, m),
            n == part.n - FRONT,
            cap == cap_of(part.n as int),
            h.q.p < n,
            j <= cap,
            f.bs@.len() == j,
            found_all(f, f.bs@),
            keep <= j,
            keep == 0 || f.bs@[keep - 1].last,
            forall|i: int| keep <= i < j ==> !(#[trigger] f.bs@[i]).last,
            viewed(m, f.u@),
            known ==> names(f.u@[0], v) && starts_at(f.u@, v, h),
            known ==> forall|i: int| 0 <= i < j ==> seen(f.u@, h, i, h.g, #[trigger] f.bs@[i]),
        ensures
            keep <= j,
            j <= cap,
            f.bs@.len() == j,
            found_all(f, f.bs@),
            keep == 0 || f.bs@[keep - 1].last,
            forall|i: int| keep <= i < j ==> !(#[trigger] f.bs@[i]).last,
            viewed(m, f.u@),
            known ==> names(f.u@[0], v) && starts_at(f.u@, v, h) && runs(f.u@, h, f.bs@),
        decreases cap - j,
    {
        let q = go_exec(h.q, j, n);
        let ghost bs = f.bs@;
        let (got, Ghost(x)) = match peek(part, dev, FRONT + q.p, Ghost(f.u@)) {
            Ok(r) => r,
            Err(_) => return Err(WalError::Io),
        };
        let ghost u = swap(f.u@, h, j as int, x);
        let ghost mut c = (0u32, Blk { data: Seq::empty(), last: false });
        proof {
            lemma_seen_more(f.u@, h, bs, x);
            assert(u == f.u@.update(FRONT + q.p, x));
            assert(viewed(m, u));
            assert(u[0] == f.u@[0] && u[slot_at(v)] == f.u@[slot_at(v)]);
            if known {
                assert(starts_at(u, v, h));
                assert forall|i: int| 0 <= i < j implies seen(u, h, i, h.g, #[trigger] bs[i]) by {
                    assert(seen(f.u@, h, i, h.g, bs[i]));
                }
            }
            if sure {
                c = lemma_next_block(m, u, v, h, bs);
                reveal(meant);
            }
        }
        f.u = Ghost(u);
        match judge(&got, q, h.g, Ghost(x), Ghost(sure), Ghost(c)) {
            Step::Bad => return Err(WalError::Corrupt),
            Step::End => {
                proof {
                    if known {
                        reveal(seen);
                        if !torn(x, q.t) {
                            let b = choose|b: Blk| b.data.len() <= LOAD && shown(x, #[trigger] text(q.p as int, next(h.g), b), q.t);
                            assert(seen(u, h, j as int, next(h.g), b));
                        }
                        assert(ends(u, h, j as int));
                    }
                }
                break;
            },
            Step::More(d, last) => {
                if j == cap {
                    return Err(WalError::Corrupt);
                }
                let ghost b = Blk { data: d@, last };
                let ghost f0 = f;
                f.loads.push(d);
                f.lasts.push(last);
                f.bs = Ghost(bs.push(b));
                j += 1;
                if last {
                    keep = j as usize;
                }
                proof {
                    let all = bs.push(b);
                    assert forall|i: int| 0 <= i < j implies is_blk(f, i, #[trigger] all[i]) by {
                        if i < bs.len() {
                            assert(is_blk(f0, i, bs[i]));
                        }
                    }
                    if known {
                        reveal(seen);
                        assert forall|i: int| 0 <= i < j implies seen(u, h, i, h.g, #[trigger] all[i]) by {
                            if i < bs.len() {
                                assert(all[i] == bs[i]);
                            }
                        }
                    }
                }
            },
        }
    }
    let ghost bs = f.bs@;
    let ghost f0 = f;
    proof {
        lemma_kept_is(bs, keep as int);
    }
    f.loads.truncate(keep);
    f.lasts.truncate(keep);
    proof {
        assert forall|i: int| 0 <= i < keep implies is_blk(f, i, #[trigger] bs.take(keep as int)[i]) by {
            assert(is_blk(f0, i, bs[i]));
        }
    }
    Ok(f)
}

// --- what `open` writes ---

/// What is promised of a crash while the device is opened.
spec fn reopening(m0: Media) -> spec_fn(Image) -> bool {
    if ring_sure(m0) {
        ring_reopens(m0)
    } else {
        any()
    }
}

proof fn lemma_told(m: Media, m0: Media, v: bool, h: Head)
    requires
        fits_in(m, h),
        seated(m, v, h),
        ring_sure(m0),
        forall|img: Image| #[trigger] m.crash_image(img) ==> reopening(m0)(img),
    ensures
        told(m, m0, h),
{
    assert forall|img: Image| #[trigger] m.crash_image(img) implies tells_of(img, m0, h) by {
        assert(reopening(m0)(img));
        lemma_tells_of(m, m0, v, h, img);
    }
}

/// Writes back the slot that counts and that it does. From then on every read finds this log.
fn pin_head<D: Disk>(part: Part, dev: &mut D, v: bool, h: Head, Ghost(u): Ghost<Image>, Ghost(d0): Ghost<DiskState>) -> (r: Result<
    Ghost<Image>,
    IoError,
>)
    requires
        part.ready(d0),
        old(dev)@ == d0,
        wide(part.n as int),
        h.q.p < ring_of(part.n as int),
        viewed(part.on(d0), u),
        ring_sure(part.on(d0)) ==> names(u[0], v) && starts_at(u, v, h),
    ensures
        part.steps(d0, final(dev)@, reopening(part.on(d0))),
        final(dev)@.dead == (r is Err),
        r is Err ==> d0.faulty,
        calls(d0, final(dev)@) <= 3,
        r matches Ok(w) ==> {
            let m = part.on(final(dev)@);
            &&& part.ready(final(dev)@)
            &&& fits_in(m, h)
            &&& seated(m, v, h)
            &&& viewed(m, w@)
            &&& forall|x: int| FRONT <= x < u.len() ==> w@[x] == u[x]
            &&& forall|img: Image| #[trigger] m.crash_image(img) ==> reopening(part.on(d0))(img)
        },
{
    let ghost m0 = part.on(d0);
    let ghost p = reopening(m0);
    let b = slot_exec(v);
    let y = make_slot(h);
    let ghost m1 = m0.write(b as int, y@);
    let ghost u1 = u.update(b as int, y@);
    proof {
        part.lemma_wf(d0);
        part.lemma_steps_refl(d0, p);
        lemma_view_write(m0, u, b as int, y@);
        if ring_sure(m0) {
            lemma_slot_again(m0, u, v, h);
            assert forall|img: Image| #[trigger] m1.crash_image(img) implies p(img) by {
                assert(m0.crash_image(img));
            }
        }
    }
    put(part, dev, b, &y, Ghost(d0), Ghost(p))?;
    let z = make_choice(v);
    let ghost m2 = m1.write(0, z@);
    let ghost u2 = u1.update(0, z@);
    proof {
        part.lemma_wf(dev@);
        lemma_view_write(m1, u1, 0, z@);
        if ring_sure(m0) {
            assert forall|img: Image| #[trigger] m2.crash_image(img) implies p(img) by {
                lemma_choice_again(m0, m1, u, v, img);
            }
        }
        assert(placed(m2, b as int, y@));
        assert(placed(m2, 0, z@));
    }
    put(part, dev, 0, &z, Ghost(d0), Ghost(p))?;
    proof {
        part.lemma_wf(dev@);
        lemma_settled(m2);
        lemma_view_flush(m2, u2);
    }
    settle(part, dev, Ghost(d0), Ghost(p))?;
    Ok(Ghost(u2))
}

/// The front stays as it is while the log is written.
proof fn lemma_mixed_seated(m: Media, m3: Media, v: bool, h: Head, bs: Seq<Blk>, k: int)
    requires
        mixed(m, m3, h, bs, k),
        fits_in(m3, h),
        seated(m3, v, h),
    ensures
        seated(m, v, h),
        fits_in(m, h),
{
    assert(m.may[0] == m3.may[0]);
    assert(m.may[slot_at(v)] == m3.may[slot_at(v)]);
}

/// While the log is written again.
proof fn lemma_again_image(m: Media, m3: Media, m0: Media, v: bool, h: Head, u: Image, bs: Seq<Blk>, k: int, img: Image)
    requires
        fits_in(m3, h),
        seated(m3, v, h),
        ring_sure(m0) ==> m3.crash_image(u) && runs(u, h, bs) && told(m3, m0, h),
        0 <= k <= bs.len(),
        mixed(m, m3, h, bs, k),
        m.crash_image(img),
    ensures
        reopening(m0)(img),
{
    if ring_sure(m0) {
        lemma_again(m, m3, m0, h, u, bs, k, img);
        lemma_mixed_seated(m, m3, v, h, bs, k);
        lemma_tells_of(m, m0, v, h, img);
    }
}

/// Writes back the log that was found.
fn rewrite<D: Disk>(part: Part, dev: &mut D, Ghost(v): Ghost<bool>, h: Head, f: &Found, Ghost(u): Ghost<Image>, Ghost(d0): Ghost<DiskState>) -> (r: Result<(), IoError>)
    requires
        part.ready(d0),
        part.ready(old(dev)@),
        part.steps(d0, old(dev)@, reopening(part.on(d0))),
        fits_in(part.on(old(dev)@), h),
        seated(part.on(old(dev)@), v, h),
        forall|img: Image| #[trigger] part.on(old(dev)@).crash_image(img) ==> reopening(part.on(d0))(img),
        f.bs@.len() <= cap_of(part.n as int),
        found_all(*f, kept(f.bs@)),
        ring_sure(part.on(d0)) ==> part.on(old(dev)@).crash_image(u) && runs(u, h, f.bs@),
    ensures
        part.steps(d0, final(dev)@, reopening(part.on(d0))),
        final(dev)@.dead == (r is Err),
        r is Err ==> d0.faulty,
        calls(old(dev)@, final(dev)@) <= kept(f.bs@).len() + 1,
        r is Ok ==> {
            let m = part.on(final(dev)@);
            &&& part.ready(final(dev)@)
            &&& fits_in(m, h)
            &&& seated(m, v, h)
            &&& lies(m, h, kept(f.bs@), kept(f.bs@).len() as int)
            &&& forall|img: Image| #[trigger] m.crash_image(img) ==> reopening(part.on(d0))(img)
        },
{
    hide(mixed);
    hide(seated);
    hide(told);
    hide(reopening);
    let ghost m0 = part.on(d0);
    let ghost p = reopening(m0);
    let ghost m3 = part.on(dev@);
    let ghost bs = f.bs@;
    let ghost cs = kept(bs);
    let k = f.loads.len();
    let n = part.n - FRONT;
    let ghost t0 = dev@.trace.len();
    proof {
        part.lemma_wf(dev@);
        lemma_kept_len(bs);
        lemma_mixed_start(m3, h, bs, k as int);
        if ring_sure(m0) {
            lemma_told(m3, m0, v, h);
        }
    }
    let mut i: usize = 0;
    while i < k
        invariant
            i <= k,
            k == cs.len(),
            cs == kept(f.bs@),
            m0 == part.on(d0),
            k <= bs.len(),
            bs.len() <= cap_of(part.n as int),
            cs == bs.take(k as int),
            found_all(*f, cs),
            n == part.n - FRONT,
            part.n == m3.may.len(),
            part.ready(d0),
            part.ready(dev@),
            part.steps(d0, dev@, p),
            p == reopening(m0),
            fits_in(m3, h),
            seated(m3, v, h),
            ring_sure(m0) ==> m3.crash_image(u) && runs(u, h, bs) && told(m3, m0, h),
            mixed(part.on(dev@), m3, h, bs, k as int),
            sent(part.on(dev@), h, bs, 0, i as int),
            t0 == old(dev)@.trace.len(),
            dev@.trace.len() == t0 + i,
        decreases k - i,
    {
        let ghost m = part.on(dev@);
        let q = go_exec(h.q, i as u64, n);
        let d = &f.loads[i];
        assert(is_blk(*f, i as int, cs[i as int]));
        assert(d@.subrange(0, d@.len() as int) =~= d@);
        let y = make(q, h.g, d.as_slice(), 0, d.len(), f.lasts[i]);
        proof {
            part.lemma_wf(dev@);
            assert(m.may.len() == m3.may.len()) by {
                reveal(mixed);
            }
            assert(y@ == made(m, h, i as int, bs[i as int]));
            lemma_mixed(m, m3, h, bs, k as int, i as int);
            let w = m.write(FRONT + q.p, y@);
            assert forall|img: Image| #[trigger] w.crash_image(img) implies p(img) by {
                lemma_again_image(w, m3, m0, v, h, u, bs, k as int, img);
            }
        }
        put(part, dev, FRONT + q.p, &y, Ghost(d0), Ghost(p))?;
        i += 1;
    }
    let ghost m = part.on(dev@);
    proof {
        part.lemma_wf(dev@);
        assert forall|img: Image| #[trigger] m.crash_image(img) implies p(img) by {
            lemma_again_image(m, m3, m0, v, h, u, bs, k as int, img);
        }
    }
    settle(part, dev, Ghost(d0), Ghost(p))?;
    proof {
        lemma_rewritten(m, m3, v, h, bs, k as int, *f);
    }
    Ok(())
}

proof fn lemma_rewritten(m: Media, m3: Media, v: bool, h: Head, bs: Seq<Blk>, k: int, f: Found)
    requires
        m.wf(),
        fits_in(m3, h),
        seated(m3, v, h),
        0 <= k <= bs.len(),
        bs.len() <= cap_of(m3.may.len() as int),
        found_all(f, bs.take(k)),
        mixed(m, m3, h, bs, k),
        sent(m, h, bs, 0, k),
    ensures
        fits_in(m.flushed(), h),
        seated(m.flushed(), v, h),
        lies(m.flushed(), h, bs.take(k), k),
{
    let (w, cs) = (m.flushed(), bs.take(k));
    lemma_mixed_seated(m, m3, v, h, bs, k);
    lemma_settled(m);
    assert forall|j: int| 0 <= j < cs.len() implies (#[trigger] cs[j]).data.len() <= LOAD by {
        assert(is_blk(f, j, cs[j]));
    }
    assert forall|j: int| 0 <= j < k implies fixed(may_at(w, h, j), made(w, h, j, #[trigger] cs[j])) by {
        lemma_spot(h.q, j, ring_of(m.may.len() as int));
        assert(cs[j] == bs[j]);
        assert(placed(m, FRONT + place(m, h, j).p, made(m, h, j, bs[j])));
    }
}

/// The log at rest but for what lies behind its end, where one block can be written.
spec fn capped(m: Media, v: bool, h: Head, cs: Seq<Blk>) -> bool {
    &&& fits_in(m, h)
    &&& seated(m, v, h)
    &&& lies(m, h, cs, cs.len() as int)
    &&& stale(may_at(m, h, cs.len() as int), place(m, h, cs.len() as int).t)
}

/// Behind a block that did not land nothing is read.
proof fn lemma_capped_image(m: Media, m0: Media, v: bool, h: Head, cs: Seq<Blk>, rs: Records, img: Image)
    requires
        capped(m, v, h, cs),
        batch(cs, cs.len() as int, rs, rs),
        ring_sure(m0) ==> ring_could(m0, rs),
        m.crash_image(img),
    ensures
        reopening(m0)(img),
{
    if ring_sure(m0) {
        lemma_open_end(m, h, cs.len() as int);
        lemma_batch(m, h, cs, cs.len() as int, rs, rs, img);
        lemma_tells_of(m, m0, v, h, img);
    }
}

/// And there anything can be written.
proof fn lemma_capped_write(m: Media, v: bool, h: Head, cs: Seq<Blk>, j: int, y: Seq<u8>)
    requires
        capped(m, v, h, cs),
        cs.len() < j < ring_of(m.may.len() as int),
    ensures
        capped(m.write(FRONT + place(m, h, j).p, y), v, h, cs),
{
    let n = ring_of(m.may.len() as int);
    let w = m.write(FRONT + place(m, h, j).p, y);
    lemma_spot(h.q, j, n);
    assert(w.may.len() == m.may.len());
    assert forall|i: int| 0 <= i <= cs.len() implies #[trigger] may_at(w, h, i) == may_at(m, h, i) by {
        assert(h.q.go(i, n).p != h.q.go(j, n).p);
    }
    assert forall|i: int| 0 <= i < cs.len() implies fixed(may_at(w, h, i), made(w, h, i, #[trigger] cs[i])) by {
        assert(may_at(w, h, i) == may_at(m, h, i));
        assert(fixed(may_at(m, h, i), made(m, h, i, cs[i])));
    }
    assert(may_at(w, h, cs.len() as int) == may_at(m, h, cs.len() as int));
}

/// The block behind the log.
proof fn lemma_cap_flush(m: Media, v: bool, h: Head, cs: Seq<Blk>, z: Seq<u8>)
    requires
        m.wf(),
        fits_in(m, h),
        seated(m, v, h),
        lies(m, h, cs, cs.len() as int),
        z.len() == BLOCK,
        aged(z, place(m, h, cs.len() as int).t),
    ensures
        0 <= FRONT + place(m, h, cs.len() as int).p < m.may.len(),
        capped(m.write(FRONT + place(m, h, cs.len() as int).p, z).flushed(), v, h, cs),
{
    let (k, n) = (cs.len() as int, ring_of(m.may.len() as int));
    let b = FRONT + place(m, h, k).p;
    let w = m.write(b, z);
    lemma_spot(h.q, k, n);
    lemma_write_wf(m, b, z);
    lemma_settled(w);
    lemma_wiped_one(w, b, place(m, h, k).t);
    let f = w.flushed();
    assert(f.may.len() == m.may.len());
    assert(w.may[0] == m.may[0] && w.may[slot_at(v)] == m.may[slot_at(v)]);
    assert forall|j: int| 0 <= j < k implies fixed(may_at(f, h, j), made(f, h, j, #[trigger] cs[j])) by {
        lemma_spot(h.q, j, n);
        assert(h.q.go(j, n).p != h.q.go(k, n).p);
        assert(fixed(may_at(m, h, j), made(m, h, j, cs[j])));
        assert(may_at(w, h, j) == may_at(m, h, j));
    }
}

proof fn lemma_capped_done(m: Media, v: bool, h: Head, cs: Seq<Blk>, rs: Records)
    requires
        m.wf(),
        capped(m, v, h, cs),
        wiped(m, h, cs.len() as int + 1, ring_of(m.may.len() as int)),
        batch(cs, cs.len() as int, rs, rs),
    ensures
        rests(m.flushed(), v, h, cs, rs),
{
    let (k, n) = (cs.len() as int, ring_of(m.may.len() as int));
    let f = m.flushed();
    lemma_wiped(m, h, k + 1);
    lemma_settled(m);
    assert forall|j: int| 0 <= j < k implies fixed(may_at(f, h, j), made(f, h, j, #[trigger] cs[j])) by {
        lemma_spot(h.q, j, n);
        assert(fixed(may_at(m, h, j), made(m, h, j, cs[j])));
    }
    assert forall|j: int| k <= j < n implies stale(#[trigger] may_at(f, h, j), place(f, h, j).t) by {
        lemma_spot(h.q, j, n);
        if j == k {
            assert(stale(may_at(m, h, k), place(m, h, k).t));
        }
    }
}

/// Ends the log behind `cs`, and makes the rest of the ring such that it can be written.
fn clear<D: Disk>(part: Part, dev: &mut D, Ghost(v): Ghost<bool>, h: Head, k: u64, Ghost(cs): Ghost<Seq<Blk>>, Ghost(rs): Ghost<Records>, Ghost(d0): Ghost<DiskState>) -> (r: Result<
    (),
    IoError,
>)
    requires
        part.ready(d0),
        part.ready(old(dev)@),
        part.steps(d0, old(dev)@, reopening(part.on(d0))),
        fits_in(part.on(old(dev)@), h),
        seated(part.on(old(dev)@), v, h),
        lies(part.on(old(dev)@), h, cs, cs.len() as int),
        k == cs.len(),
        batch(cs, cs.len() as int, rs, rs),
        ring_sure(part.on(d0)) ==> ring_could(part.on(d0), rs),
        forall|img: Image| #[trigger] part.on(old(dev)@).crash_image(img) ==> reopening(part.on(d0))(img),
    ensures
        part.steps(d0, final(dev)@, reopening(part.on(d0))),
        final(dev)@.dead == (r is Err),
        r is Err ==> d0.faulty,
        calls(old(dev)@, final(dev)@) <= part.n - FRONT - k + 2,
        r is Ok ==> {
            &&& part.ready(final(dev)@)
            &&& rests(part.on(final(dev)@), v, h, cs, rs)
            &&& forall|img: Image| #[trigger] part.on(final(dev)@).crash_image(img) ==> reopening(part.on(d0))(img)
        },
{
    hide(capped);
    hide(seated);
    hide(reopening);
    hide(batch);
    let ghost m0 = part.on(d0);
    let ghost p = reopening(m0);
    let ghost m = part.on(dev@);
    let n = part.n - FRONT;
    let q = go_exec(h.q, k, n);
    let z = blank(q.t);
    let ghost w = m.write(FRONT + q.p, z@);
    proof {
        part.lemma_wf(dev@);
        lemma_cap_flush(m, v, h, cs, z@);
        assert forall|img: Image| #[trigger] w.crash_image(img) implies p(img) by {
            lemma_cap_image(m, m0, v, h, cs, rs, z@, img);
        }
    }
    put(part, dev, FRONT + q.p, &z, Ghost(d0), Ghost(p))?;
    settle(part, dev, Ghost(d0), Ghost(p))?;
    let ghost ok = |x: Media| capped(x, v, h, cs);
    proof {
        assert forall|x: Media, j: int, y: Seq<u8>|
            #![trigger x.write(FRONT + place(x, h, j).p, y)]
            x.may.len() == part.n && x.wf() && ok(x) && k + 1 <= j < ring_of(part.n as int) && aged(y, place(x, h, j).t) implies ok(
            x.write(FRONT + place(x, h, j).p, y),
        ) by {
            lemma_capped_write(x, v, h, cs, j, y);
        }
        assert forall|x: Media, img: Image| #[trigger] ok(x) && x.may.len() == part.n && #[trigger] x.crash_image(img) implies p(img) by {
            lemma_capped_image(x, m0, v, h, cs, rs, img);
        }
    }
    wipe(part, dev, h, k + 1, Ghost(d0), Ghost(p), Ghost(ok))?;
    let ghost x = part.on(dev@);
    proof {
        part.lemma_wf(dev@);
        assert(ok(x));
        lemma_capped_done(x, v, h, cs, rs);
    }
    settle(part, dev, Ghost(d0), Ghost(p))
}

proof fn lemma_cap_image(m: Media, m0: Media, v: bool, h: Head, cs: Seq<Blk>, rs: Records, z: Seq<u8>, img: Image)
    requires
        m.wf(),
        fits_in(m, h),
        seated(m, v, h),
        lies(m, h, cs, cs.len() as int),
        batch(cs, cs.len() as int, rs, rs),
        ring_sure(m0) ==> ring_could(m0, rs),
        forall|x: Image| #[trigger] m.crash_image(x) ==> reopening(m0)(x),
        z.len() == BLOCK,
        aged(z, place(m, h, cs.len() as int).t),
        m.write(FRONT + place(m, h, cs.len() as int).p, z).crash_image(img),
    ensures
        reopening(m0)(img),
{
    if ring_sure(m0) {
        let k = cs.len() as int;
        let w = m.write(FRONT + place(m, h, k).p, z);
        lemma_spot(h.q, k, ring_of(m.may.len() as int));
        lemma_told(m, m0, v, h);
        assert(kept(cs) == cs) by {
            lemma_kept_is(cs, k);
            assert(cs.take(k) =~= cs);
        }
        lemma_cap(m, m0, h, cs, rs, z, img);
        assert(w.may[0] == m.may[0] && w.may[slot_at(v)] == m.may[slot_at(v)]);
        lemma_tells_of(w, m0, v, h, img);
    }
}

/// What was found is what recovery could yield, and there is something.
proof fn lemma_found(d: DiskState, m0: Media, u: Image, v: bool, h: Head, bs: Seq<Blk>)
    requires
        wide(m0.may.len() as int),
        viewed(m0, u),
        trusty(d, m0) ==> names(u[0], v) && starts_at(u, v, h) && runs(u, h, bs),
    ensures
        ring_sure(m0) ==> tells(loads(kept(bs))),
        trusty(d, m0) ==> forall|rs: Records| #[trigger] stores(loads(kept(bs)), rs) && rs.len() > 0 ==> ring_could(m0, rs),
{
    assert(m0.crash_image(u));
    if ring_sure(m0) {
        assert(ring_good(u));
        let k = choose|k: Head| #[trigger] starts_at(u, v, k) && sound(u, k);
        lemma_slot_inj(h, k);
    }
    if trusty(d, m0) {
        assert forall|rs: Records| #[trigger] stores(loads(kept(bs)), rs) && rs.len() > 0 implies ring_could(m0, rs) by {
            assert(finds(u, h, rs));
            assert(ring_reads(u, rs));
        }
    }
}

/// The log's bytes, as `records_in` wants them.
proof fn lemma_found_loads(f: Found, cs: Seq<Blk>)
    requires
        found_all(f, cs),
    ensures
        f.loads@.map_values(|x: Vec<u8>| x@) == loads(cs),
{
    let ps = f.loads@.map_values(|x: Vec<u8>| x@);
    assert forall|j: int| 0 <= j < cs.len() implies ps[j] == loads(cs)[j] by {
        assert(is_blk(f, j, cs[j]));
    }
    assert(ps =~= loads(cs));
}

impl Ring {
    /// Finds the records, and leaves a log that can grow at once: `Journal` needs a `turn` first. If recovery is sure to succeed whatever a crash left, it does; then a crash
    /// meanwhile changes nothing, and one later only leaves less to choose from. Nothing is asked of the device: what is not a ring is refused, or read as one.
    ///
    /// Every block of the ring is written: any of them may be one that a crash left half written, which a read need not show.
    pub fn open<D: Disk>(part: Part, dev: &mut D) -> (r: Result<(Ring, Vec<Vec<u8>>), WalError>)
        requires
            part.ready(old(dev)@),
            holds_ring(part),
        ensures
            part.steps(old(dev)@, final(dev)@, any()),
            final(dev)@.dead ==> r is Err,
            calls(old(dev)@, final(dev)@) <= part.n + 3,
            ring_sure(part.on(old(dev)@)) ==> part.steps(old(dev)@, final(dev)@, ring_reopens(part.on(old(dev)@))),
            r matches Ok((j, recs)) ==> {
                let rs = recs@.map_values(|x: Vec<u8>| x@);
                &&& j.inv(final(dev)@)
                &&& j.part() == part
                &&& j.settled()
                &&& j@.synced == rs
                &&& j@.buffered.len() == 0
                &&& rs.len() > 0
                &&& encode(rs).len() <= LOAD * j.cap()
                &&& ring_sure(part.on(old(dev)@)) || !old(dev)@.faulty ==> ring_could(part.on(old(dev)@), rs)
                &&& ring_sure(part.on(old(dev)@)) ==> forall|img: Image| #[trigger]
                    part.on(final(dev)@).crash_image(img) ==> ring_reopens(part.on(old(dev)@))(img)
            },
            r matches Err(e) ==> {
                &&& !(e is Full)
                &&& e is Io ==> old(dev)@.faulty
                &&& e is Corrupt ==> old(dev)@.faulty || !ring_sure(part.on(old(dev)@))
            },
    {
        hide(ring_reopens);
        hide(ring_sure);
        hide(seated);
        hide(viewed);
        let ghost d0 = dev@;
        let ghost m0 = part.on(d0);
        let ghost p = reopening(m0);
        proof {
            part.lemma_steps_refl(d0, any());
            part.lemma_steps_refl(d0, p);
            part.lemma_wf(d0);
        }
        let (v, h, Ghost(u0)) = find_head(part, dev)?;
        let f = read_log(part, dev, Ghost(v), h, Ghost(u0))?;
        let ghost (u, bs) = (f.u@, f.bs@);
        let ghost cs = kept(bs);
        proof {
            lemma_found(d0, m0, u, v, h, bs);
            lemma_found_loads(f, cs);
            lemma_kept_len(bs);
        }
        let recs = match records_in(&f.loads) {
            Some(r) => r,
            None => return Err(WalError::Corrupt),
        };
        let ghost rs = recs@.map_values(|x: Vec<u8>| x@);
        if recs.len() == 0 {
            proof {
                if ring_sure(m0) {
                    let r = choose|r: Records| #[trigger] stores(loads(cs), r) && r.len() > 0;
                    lemma_one_reading(loads(cs), r, rs);
                }
            }
            return Err(WalError::Corrupt);
        }
        let k = f.loads.len();
        proof {
            assert(cs.take(cs.len() as int) =~= cs);
            assert(batch(cs, cs.len() as int, rs, rs));
            lemma_open_len(f, cs, rs);
        }
        let r = open_writes(part, dev, v, h, &f, Ghost(rs), Ghost(d0));
        proof {
            part.lemma_steps_weaken(d0, dev@, p, any());
            assert(ring_sure(m0) ==> p == ring_reopens(m0));
        }
        if r.is_err() {
            return Err(WalError::Io);
        }
        let buf: Vec<u8> = Vec::new();
        assert(encode(Seq::<Seq<u8>>::empty()) =~= Seq::empty());
        assert(buf@ =~= encode(Seq::<Seq<u8>>::empty()));
        Ok((
            Ring { part, live: true, v, h, used: k as u64, buf, cs: Ghost(cs), synced: Ghost(rs), buffered: Ghost(Seq::empty()) },
            recs,
        ))
    }
}

proof fn lemma_open_len(f: Found, cs: Seq<Blk>, rs: Records)
    requires
        found_all(f, cs),
        stores(loads(cs), rs),
    ensures
        encode(rs).len() <= LOAD * cs.len(),
{
    assert forall|j: int| 0 <= j < loads(cs).len() implies (#[trigger] loads(cs)[j]).len() <= LOAD by {
        assert(is_blk(f, j, cs[j]));
    }
    lemma_loads_len(loads(cs));
}

/// All that `open` writes.
fn open_writes<D: Disk>(part: Part, dev: &mut D, v: bool, h: Head, f: &Found, Ghost(rs): Ghost<Records>, Ghost(d0): Ghost<DiskState>) -> (r: Result<
    (),
    IoError,
>)
    requires
        part.ready(d0),
        old(dev)@ == d0,
        wide(part.n as int),
        h.q.p < ring_of(part.n as int),
        viewed(part.on(d0), f.u@),
        f.bs@.len() <= cap_of(part.n as int),
        found_all(*f, kept(f.bs@)),
        ring_sure(part.on(d0)) ==> names(f.u@[0], v) && starts_at(f.u@, v, h) && runs(f.u@, h, f.bs@) && ring_could(part.on(d0), rs),
        batch(kept(f.bs@), kept(f.bs@).len() as int, rs, rs),
    ensures
        part.steps(d0, final(dev)@, reopening(part.on(d0))),
        final(dev)@.dead == (r is Err),
        r is Err ==> d0.faulty,
        calls(d0, final(dev)@) <= part.n + 3,
        r is Ok ==> {
            &&& part.ready(final(dev)@)
            &&& rests(part.on(final(dev)@), v, h, kept(f.bs@), rs)
            &&& forall|img: Image| #[trigger] part.on(final(dev)@).crash_image(img) ==> reopening(part.on(d0))(img)
        },
{
    hide(batch);
    hide(reopening);
    hide(seated);
    let ghost (u, bs) = (f.u@, f.bs@);
    let ghost m0 = part.on(d0);
    let ghost cs = kept(bs);
    proof {
        part.lemma_wf(d0);
        lemma_kept_len(bs);
    }
    let Ghost(w) = pin_head(part, dev, v, h, Ghost(u), Ghost(d0))?;
    proof {
        part.lemma_wf(dev@);
        if ring_sure(m0) {
            lemma_same_ring(u, w, h);
            assert(runs(w, h, bs) == runs(u, h, bs));
        }
        assert(part.on(dev@).crash_image(w));
    }
    rewrite(part, dev, Ghost(v), h, f, Ghost(w), Ghost(d0))?;
    clear(part, dev, Ghost(v), h, f.loads.len() as u64, Ghost(cs), Ghost(rs), Ghost(d0))
}

} // verus!
