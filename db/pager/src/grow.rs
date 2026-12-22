//! A database's file may be made longer between two lives, by blocks of any contents at its end: what `open` finds then is
//! what it would have found before. The pages are the last part of the file, and those from the high-water mark on were
//! never used. So the size given to `create` is no limit, and no code has to run on the file to raise it.
use crate::duo::*;
use crate::kv::*;
use crate::pager::*;
use crate::redo::*;
use crate::vol::*;
use db_disk::disk::*;
use db_disk::page::*;
#[allow(unused_imports)]
use db_disk::wal::*;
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

/// The log and the pages of a device and of the one it was cut from.
proof fn lemma_cuts(img: Image, len: nat, k: u64)
    requires
        1 + k <= len <= img.len() <= u64::MAX,
    ensures
        log_of(k, img) == log_of(k, img.take(len as int)),
        file_of(k, img).len() == img.len() - 1 - k,
        file_of(k, img.take(len as int)) == file_of(k, img).take(len - 1 - k),
{
    assert(log_of(k, img) =~= log_of(k, img.take(len as int)));
    assert(file_of(k, img.take(len as int)) =~= file_of(k, img).take(len - 1 - k));
}

proof fn lemma_redo_take(f: Image, rs: Records, n: int)
    requires
        0 <= n <= f.len(),
    ensures
        redo(pages_of(f.take(n)), rs) == redo(pages_of(f), rs).take(n),
        trim(redo(pages_of(f.take(n)), rs)) == trim(redo(pages_of(f), rs)).take(n),
{
    let (s, t) = (redo(pages_of(f.take(n)), rs), redo(pages_of(f), rs));
    assert(s =~= t.take(n));
    if n > 0 {
        assert(s[0] == t[0]);
    }
    assert(trim(s) =~= trim(t).take(n));
}

/// What `img`, of a longer device, recovers to, if what it was cut from can be recovered.
proof fn lemma_longer_image(img: Image, len: nat, r: Option<Pgs>)
    requires
        len <= img.len() <= u64::MAX,
        !rec(img.take(len as int), None),
        rec(img, r),
    ensures
        r is Some,
        img.len() - len <= r->0.len() <= img.len(),
        rec(img.take(len as int), Some(r->0.take(r->0.len() - (img.len() - len)))),
{
    hide(recovers);
    hide(wal_good);
    hide(redo);
    hide(trim);
    hide(pages_of);
    hide(log_of);
    hide(file_of);
    let short = img.take(len as int);
    let k = choose|n: u64| #[trigger] laid(short, n) && wal_good(log_of(n, short));
    assert(laid(img, k));
    lemma_cuts(img, len, k);
    assert(!rec(img, None));
    let (o, rs) = choose|o: u64, rs: Records| #[trigger]
        laid(img, o) && #[trigger] recovers(log_of(o, img), rs) && r->0 == trim(redo(pages_of(file_of(o, img)), rs));
    lemma_laid(img, k, o);
    lemma_redo_take(file_of(k, img), rs, len - 1 - k);
    assert(r->0.len() == img.len() - 1 - k) by {
        reveal(redo);
        reveal(trim);
        reveal(pages_of);
    }
    assert(recovers(log_of(k, short), rs));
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
    lemma_longer_image(img, len, x);
    let t = x->0;
    let s = t.take(t.len() - (img.len() - len));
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
