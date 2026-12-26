//! A database's file may be made longer between two lives, by blocks of any contents at its end: what `open` finds then is
//! what it would have found before. The pages are the last part of the file, and those from the high-water mark on were
//! never used. So the size given to `create` is no limit, and no code has to run on the file to raise it. The root says how large
//! the device was; `Store::open` commits one with the new size, as every checkpoint commits its own, and refuses a device that is smaller.
use crate::duo::*;
use crate::kv::*;
use crate::pager::*;
use crate::redo::*;
use crate::store::*;
use crate::tree::*;
use crate::vol::*;
use db_disk::disk::*;
use db_disk::page::*;
#[allow(unused_imports)]
use db_disk::wal::*;
use db_disk::either::*;
use dbspec::bytes::KvMap;
use dbspec::lift::*;
use dbspec::seams::*;
use vstd::prelude::*;

verus! {

/// After a crash at `m` the device was found, and `post` is it, perhaps longer.
pub open spec fn grows_to(m: Media, post: Media) -> bool {
    &&& post.wf()
    &&& m.may.len() <= post.may.len() <= u64::MAX
    &&& forall|b: int, i: int| 0 <= b < m.may.len() && 0 <= i < BLOCK ==> (#[trigger] post.may[b][i]).subset_of(m.may[b][i])
}

/// The device before it grew.
pub open spec fn cut_to(post: Media, len: nat) -> Media {
    Media { cur: post.cur.take(len as int), may: post.may.take(len as int), loose: post.loose.take(len as int) }
}

pub proof fn lemma_cut_to(m: Media, post: Media)
    requires
        grows_to(m, post),
    ensures
        m.crashes_to(cut_to(post, m.may.len())),
        grows_to(cut_to(post, m.may.len()), post),
{
    let c = cut_to(post, m.may.len());
    assert forall|b: int, i: int| 0 <= b < m.may.len() && 0 <= i < BLOCK implies (#[trigger] c.may[b][i]).subset_of(m.may[b][i]) by {
        assert(c.may[b][i] == post.may[b][i]);
    }
    assert forall|b: int, i: int| 0 <= b < c.cur.len() && 0 <= i < BLOCK implies (#[trigger] c.may[b][i]).contains(c.cur[b][i]) by {
        assert(post.may[b][i].contains(post.cur[b][i]));
    }
    assert forall|b: int| 0 <= b < c.cur.len() implies (#[trigger] c.cur[b]).len() == BLOCK by {
        assert(c.cur[b] == post.cur[b]);
    }
    assert forall|b: int| 0 <= b < c.may.len() implies (#[trigger] c.may[b]).len() == BLOCK by {
        assert(c.may[b] == post.may[b]);
    }
}

/// `s` with more pages is as much a database as `s`, and the same.
proof fn lemma_more_pages(s: Pgs, t: Pgs, a: Meta, fl: Seq<u64>, foot: Set<u64>, m: KvMap)
    requires
        0 < s.len() <= t.len(),
        t.take(s.len() as int) == s,
        is_db(s, a, fl, foot, m),
    ensures
        is_db(t, a, fl, foot, m),
{
    assert forall|b: int| 0 <= b < s.len() implies #[trigger] t[b] == s[b] by {
        assert(t.take(s.len() as int)[b] == t[b]);
    }
    assert forall|i: int| 0 <= i < fl.len() implies #[trigger] free_at(t, a, fl, i) by {
        assert(free_at(s, a, fl, i));
    }
    assert forall|x: u64| #[trigger] used(a, fl, x) implies (t[x as int] matches Some(d) && d.len() == PAGE) by {
        assert(s[x as int] is Some);
    }
    assert(formed(t, a, fl));
    lemma_used_map(s, a, fl);
    lemma_used_map(t, a, fl);
    assert(used_map(s, a, fl) =~= used_map(t, a, fl));
}

/// The log and the blocks of a device and of the one it was cut from.
proof fn lemma_cuts(img: Image, len: nat, k: u64)
    requires
        1 + k <= len <= img.len() <= u64::MAX,
    ensures
        log_of(k, img) == log_of(k, img.take(len as int)),
        blocks_in(k, img).len() == img.len() - 1 - k,
        blocks_in(k, img.take(len as int)) == blocks_in(k, img).take(len - 1 - k),
        log_good(k, img) == log_good(k, img.take(len as int)),
        forall|rs: Records| #[trigger] log_reads(k, img, rs) == log_reads(k, img.take(len as int), rs),
{
    assert(log_of(k, img) =~= log_of(k, img.take(len as int)));
    lemma_same_log(k, img, img.take(len as int));
    assert(file_of(k, img.take(len as int)) =~= file_of(k, img).take(len - 1 - k));
    assert(blocks_in(k, img.take(len as int)) =~= blocks_in(k, img).take(len - 1 - k));
}

proof fn lemma_redo_take(t: Pgs, rs: Records, n: int)
    requires
        0 <= n <= t.len(),
    ensures
        redo(t.take(n), rs) == redo(t, rs).take(n),
        trim(redo(t.take(n), rs)) == trim(redo(t, rs)).take(n),
{
    let (s, u) = (redo(t.take(n), rs), redo(t, rs));
    assert(s =~= u.take(n));
    if n > 0 {
        assert(s[0] == u[0]);
    }
    assert(trim(s) =~= trim(u).take(n));
}

/// The tables stay where they are: a root leads to the same ones whatever is behind the blocks it knows of.
proof fn lemma_longer_tables(rs: Records, m: Maps, r: Pgs, n: int, len: int, k: int)
    requires
        rooted(rs, m, r.take(n), k, len),
        n == len - 1 - k,
        0 <= n <= r.len(),
        0 <= k,
    ensures
        rooted(rs, m, r, k, 1 + k + r.len()),
{
    let c = root_pages(rs[0], k);
    let q = r.take(n);
    lemma_inside(n, c);
    assert forall|s: int| 0 <= s < mid_count(c) implies is_at(r, mid_block(s, m.mid_ver(s) as int), m.mid_ver(s), #[trigger] m.mids[s]) by {
        assert(is_at(q, mid_block(s, m.mid_ver(s) as int), m.mid_ver(s), m.mids[s]));
    }
    assert forall|t: int| 0 <= t < low_count(c) implies is_at(r, low_block(t, m.low_ver(t) as int), m.low_ver(t), #[trigger] m.lows[t]) by {
        assert(is_at(q, low_block(t, m.low_ver(t) as int), m.low_ver(t), m.lows[t]));
    }
}

/// And show the same pages, with others behind that hold nothing.
proof fn lemma_longer_shown(rs: Records, m: Maps, r: Pgs, n: int, k: u64)
    requires
        0 <= n <= r.len(),
        0 <= root_pages(rs[0], k as int) <= page_count(n),
    ensures
        page_count(n) <= page_count(r.len() as int),
        shown(m, r, rs, k).len() == page_count(r.len() as int),
        shown(m, r.take(n), rs, k) == shown(m, r, rs, k).take(page_count(n)),
{
    let c = root_pages(rs[0], k as int);
    lemma_more_room(n, r.len() as int);
    lemma_inside(n, c);
    let (x, y) = (m.data(r.take(n), c, page_count(n)), m.data(r, c, page_count(r.len() as int)));
    assert(x =~= y.take(page_count(n)));
    lemma_redo_take(y, rs.skip(1), page_count(n));
}

/// What `img`, of a longer device, recovers to, if what it was cut from can be recovered: the first of its pages are `q` pages of that.
proof fn lemma_longer_image(img: Image, len: nat, r: Option<Pgs>) -> (q: int)
    requires
        len <= img.len() <= u64::MAX,
        !rec(img.take(len as int), None),
        rec(img, r),
    ensures
        r is Some,
        0 <= q <= r->0.len() <= img.len(),
        rec(img.take(len as int), Some(r->0.take(q))),
{
    hide(redo);
    hide(trim);
    hide(blocks_in);
    hide(log_of);
    hide(rooted);
    hide(shown);
    let short = img.take(len as int);
    let k = choose|n: u64| #[trigger]
        laid(short, n) && log_good(n, short) && forall|rs: Records| #[trigger]
            log_reads(n, short, rs) ==> exists|m: Maps| #[trigger] rooted(rs, m, blocks_in(n, short), n as int, short.len() as int);
    assert(laid(img, k));
    lemma_cuts(img, len, k);
    let (a, b) = (blocks_in(k, short), blocks_in(k, img));
    let n = len - 1 - k;
    assert forall|rs: Records| #[trigger] log_reads(k, img, rs) implies exists|m: Maps| #[trigger]
        rooted(rs, m, b, k as int, img.len() as int) by {
        let m = choose|m: Maps| #[trigger] rooted(rs, m, a, k as int, len as int);
        lemma_longer_tables(rs, m, b, n, len as int, k as int);
    }
    assert(file_ok(img));
    let (o, rs, m) = choose|o: u64, rs: Records, m: Maps| #[trigger] finds(img, o, rs, m) && r->0 == shown(m, blocks_in(o, img), rs, o);
    lemma_laid(img, k, o);
    let u = lemma_read_so(short, k, rs);
    lemma_longer_tables(rs, u, b, n, len as int, k as int);
    lemma_rooted_one(rs, u, m, b, k as int, img.len() as int);
    lemma_rooted_pages(rs, u, a, k as int, len as int);
    lemma_longer_shown(rs, m, b, n, k);
    lemma_inside(b.len() as int, page_count(b.len() as int));
    page_count(n)
}

/// A file of no pages is no database.
proof fn lemma_no_pages(s: Pgs)
    requires
        s.len() == 0,
    ensures
        map_of()(s) is None,
{
    assert forall|v: KvMap| !#[trigger] has_db(s, v) by {
        if has_db(s, v) {
            let (a, fl, foot) = choose|a: Meta, fl: Seq<u64>, foot: Set<u64>| #[trigger] is_db(s, a, fl, foot, v);
            assert(formed(s, a, fl));
        }
    }
}

/// More pages hold the same map.
proof fn lemma_more_map(s: Pgs, t: Pgs)
    requires
        0 < s.len() <= t.len() <= u64::MAX,
        t.take(s.len() as int) == s,
        map_of()(s) is Some,
    ensures
        map_of()(t) == map_of()(s),
{
    hide(is_db);
    let v = choose|v: KvMap| #[trigger] has_db(s, v);
    assert(has_db(s, v));
    let (a, fl, foot) = choose|a: Meta, fl: Seq<u64>, foot: Set<u64>| #[trigger] is_db(s, a, fl, foot, v);
    lemma_more_pages(s, t, a, fl, foot, v);
    assert(has_db(t, v));
    lemma_map_of(s, v);
    lemma_map_of(t, v);
}

proof fn lemma_grown_cut(m: Media, n: Media, img: Image)
    requires
        grows_to(m, n),
        n.crash_image(img),
    ensures
        m.crash_image(img.take(m.may.len() as int)),
        m.may.len() <= img.len() <= u64::MAX,
{
    let short = img.take(m.may.len() as int);
    assert forall|b: int| 0 <= b < short.len() implies block_image(m.may[b], #[trigger] short[b]) by {
        assert(block_image(n.may[b], img[b]));
        assert forall|i: int| 0 <= i < BLOCK implies (#[trigger] m.may[b][i]).contains(short[b][i]) by {
            assert(n.may[b][i].contains(img[b][i]));
            assert(n.may[b][i].subset_of(m.may[b][i]));
        }
    }
}

proof fn lemma_grown_one(m: Media, n: Media, r: Option<KvMap>)
    requires
        grows_to(m, n),
        !recovers_to(m).contains(None),
        recovers_to(n).contains(r),
    ensures
        recovers_to(m).contains(r),
{
    hide(map_of);
    hide(rec);
    hide(grows_to);
    let len = m.may.len();
    let x = choose|x: Option<Pgs>| #[trigger] outcomes(n).contains(x) && then(x, map_of()) == r;
    let img = choose|img: Image| #[trigger] n.crash_image(img) && rec(img, x);
    let short = img.take(len as int);
    lemma_grown_cut(m, n, img);
    if rec(short, None) {
        assert(outcomes(m).contains(None));
        assert(then(None::<Pgs>, map_of()) == None::<KvMap>);
        assert(recovers_to(m).contains(None));
    }
    let q = lemma_longer_image(img, len, x);
    let t = x->0;
    let s = t.take(q);
    assert(outcomes(m).contains(Some(s)));
    assert(recovers_to(m).contains(then(Some(s), map_of())));
    if s.len() == 0 {
        lemma_no_pages(s);
    }
    lemma_more_map(s, t);
}

/// Growth adds no outcome.
pub proof fn lemma_grown(m: Media, n: Media)
    requires
        grows_to(m, n),
        !recovers_to(m).contains(None),
    ensures
        no_worse(m, n),
{
    let len = m.may.len();
    lemma_cur_image(n);
    lemma_possible(n);
    lemma_lift_possible(outcomes(n), map_of());
    assert forall|r: Option<KvMap>| #[trigger] recovers_to(n).contains(r) implies recovers_to(m).contains(r) by {
        lemma_grown_one(m, n, r);
    }
}

} // verus!
