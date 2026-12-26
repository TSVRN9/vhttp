//! What `open` looks at when it may assume nothing of the file: page 0 and the free list. The tree is `dbtree::check`'s.
//! What is accepted is a store `pager` could have left, and what it could have left is accepted.
use crate::fmt::*;
use crate::pager::*;
use crate::redo::*;
use crate::refused::*;
use crate::vol::*;
use db_disk::disk::*;
use db_disk::page::PAGE;
use dbspec::seams::*;
#[cfg(verus_only)]
use dbtree::check::{count, lemma_count, yes};
#[allow(unused_imports)]
use db_disk::part::*;
use vstd::prelude::*;

verus! {

pub fn same(a: &Vec<u8>, b: &Vec<u8>) -> (r: bool)
    ensures
        r == (a@ == b@),
{
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < a.len()
        invariant
            i <= a@.len() == b@.len(),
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

/// Entry `i` was read, and points to entry `i - 1`, or to `cur`.
spec fn seen(w: Pgs, m: Meta, fl: Seq<u64>, cur: u64, i: int) -> bool {
    1 <= fl[i] < m.hwm && w[fl[i] as int] == Some(link(if i == 0 { cur } else { fl[i - 1] }))
}

/// Following the links from `m.head` led over `fl` (the last first) to `cur`.
spec fn walked(w: Pgs, m: Meta, fl: Seq<u64>, cur: u64, av: Seq<bool>) -> bool {
    &&& m.head == if fl.len() == 0 { cur } else { fl.last() }
    &&& forall|i: int, j: int| #![trigger fl[i], fl[j]] 0 <= i < j < fl.len() ==> fl[i] != fl[j]
    &&& forall|i: int| 0 <= i < fl.len() ==> #[trigger] seen(w, m, fl, cur, i)
    &&& av.len() == m.hwm
    &&& forall|x: u64| #[trigger] yes(av, x) <==> used(m, fl, x)
}

/// `gl` ends in `fl`, and `cur` is what comes before.
spec fn ends(gl: Seq<u64>, fl: Seq<u64>, cur: u64) -> bool {
    let d = gl.len() - fl.len();
    d >= 0 && gl.skip(d) == fl && cur == if d == 0 { 0 } else { gl[d - 1] }
}

proof fn lemma_walk(w: Pgs, m: Meta, fl: Seq<u64>, cur: u64, av: Seq<bool>, next: u64)
    requires
        walked(w, m, fl, cur, av),
        yes(av, cur),
        w[cur as int] == Some(link(next)),
    ensures
        walked(w, m, seq![cur] + fl, next, av.update(cur as int, false)),
{
    let f1 = seq![cur] + fl;
    let a1 = av.update(cur as int, false);
    assert(used(m, fl, cur));
    assert forall|i: int, j: int| #![trigger f1[i], f1[j]] 0 <= i < j < f1.len() implies f1[i] != f1[j] by {
        if i > 0 {
            assert(fl[i - 1] != fl[j - 1]);
        } else {
            assert(fl.contains(fl[j - 1]));
            assert(f1[j] == fl[j - 1]);
        }
    }
    assert forall|i: int| 0 <= i < f1.len() implies #[trigger] seen(w, m, f1, next, i) by {
        if i > 0 {
            assert(seen(w, m, fl, cur, i - 1));
        }
    }
    assert forall|x: u64| #[trigger] yes(a1, x) <==> used(m, f1, x) by {
        assert(yes(av, x) <==> used(m, fl, x));
        assert(f1[0] == cur);
        if fl.contains(x) {
            let i = choose|i: int| 0 <= i < fl.len() && fl[i] == x;
            assert(f1[i + 1] == x);
        }
        if f1.contains(x) {
            let i = choose|i: int| 0 <= i < f1.len() && f1[i] == x;
            if i > 0 {
                assert(fl[i - 1] == x);
            }
        }
    }
    if fl.len() == 0 {
        assert(f1.last() == cur);
    } else {
        assert(f1.last() == fl.last());
    }
}

/// A free list that ends in `fl` ends in the longer list too.
proof fn lemma_walk_ends(w: Pgs, m: Meta, fl: Seq<u64>, cur: u64, next: u64, gl: Seq<u64>)
    requires
        cur != 0,
        w[cur as int] == Some(link(next)),
        free_ok(w, m, gl),
        ends(gl, fl, cur),
    ensures
        ends(gl, seq![cur] + fl, next),
{
    let d = gl.len() - fl.len();
    assert(free_at(w, m, gl, d - 1));
    let y: u64 = if d - 1 == 0 { 0 } else { gl[d - 2] };
    lemma_link(y);
    lemma_link(next);
    lemma_le64_inj(y, next);
    assert(gl.skip(d - 1) =~= seq![gl[d - 1]] + gl.skip(d));
}

/// A free list of `w` that ends in `fl` goes on with a page not seen yet, a link.
proof fn lemma_goes_on(w: Pgs, m: Meta, fl: Seq<u64>, cur: u64, av: Seq<bool>, gl: Seq<u64>)
    requires
        walked(w, m, fl, cur, av),
        cur != 0,
        formed(w, m, gl),
        ends(gl, fl, cur),
    ensures
        yes(av, cur),
        exists|y: u64| w[cur as int] == Some(#[trigger] link(y)),
{
    let d = gl.len() - fl.len();
    assert(free_at(w, m, gl, d - 1));
    if fl.contains(cur) {
        let i = choose|i: int| 0 <= i < fl.len() && fl[i] == cur;
        assert(gl.skip(d)[i] == gl[d + i]);
        assert(gl[d - 1] != gl[d + i]);
    }
    assert(used(m, fl, cur));
}

/// The free list, and which of the pages below `m.hwm` are in use. `Ok(Err(p))`: there is no such list, as was seen at page `p`.
fn free_list<D: Disk>(vol: &Vol<D>, m: &Meta) -> (r: Result<Result<(Ghost<Seq<u64>>, Vec<bool>), u64>, DbError>)
    requires
        vol.inv(),
        !vol.dead(),
        vol.lent() is None,
        1 <= m.hwm <= vol.pgs().len(),
        vol.pgs().len() <= usize::MAX,
        stored_to(vol.pgs(), m.hwm as int),
    ensures
        r matches Ok(Ok((fl, av))) ==> {
            &&& free_ok(vol.pgs(), *m, fl@)
            &&& av@.len() == m.hwm
            &&& forall|x: u64| #[trigger] yes(av@, x) <==> used(*m, fl@, x)
        },
        r matches Ok(Err(_)) ==> forall|gl: Seq<u64>| !#[trigger] formed(vol.pgs(), *m, gl),
        r is Err ==> vol.faulty(),
{
    let ghost w = vol.pgs();
    let n = m.hwm as usize;
    let mut av: Vec<bool> = Vec::with_capacity(n);
    while av.len() < n
        invariant
            av@.len() <= n,
            forall|i: int| 0 <= i < av@.len() ==> av@[i] == (i != 0),
        decreases n - av@.len(),
    {
        let i = av.len();
        av.push(i != 0);
    }
    let ghost mut fl: Seq<u64> = Seq::empty();
    let mut cur = m.head;
    proof {
        assert forall|gl: Seq<u64>| #[trigger] formed(w, *m, gl) implies ends(gl, fl, cur) by {
            assert(gl.skip(gl.len() as int) =~= fl);
        }
    }
    while cur != 0
        invariant
            vol.inv(),
            !vol.dead(),
            vol.lent() is None,
            w == vol.pgs(),
            m.hwm <= w.len() <= usize::MAX,
            stored_to(w, m.hwm as int),
            walked(w, *m, fl, cur, av@),
            forall|gl: Seq<u64>| #[trigger] formed(w, *m, gl) ==> ends(gl, fl, cur),
        decreases count(av@),
    {
        proof {
            assert forall|gl: Seq<u64>| #[trigger] formed(w, *m, gl) implies yes(av@, cur) && exists|y: u64|
                w[cur as int] == Some(#[trigger] link(y)) by {
                lemma_goes_on(w, *m, fl, cur, av@, gl);
            }
        }
        if cur >= av.len() as u64 || !av[cur as usize] {
            return Ok(Err(cur));
        }
        assert(yes(av@, cur));
        assert(w[cur as int] is Some);
        let d = vol.read(cur)?;
        let next = get_le64(&d, 0);
        let e = link_of(next);
        if !same(&d, &e) {
            proof {
                assert forall|y: u64| #[trigger] link(y) == d@ implies false by {
                    lemma_link(y);
                    lemma_le64_inj(y, next);
                }
            }
            return Ok(Err(cur));
        }
        proof {
            lemma_walk(w, *m, fl, cur, av@, next);
            lemma_count(av@, cur as int);
            assert forall|gl: Seq<u64>| #[trigger] formed(w, *m, gl) implies ends(gl, seq![cur] + fl, next) by {
                lemma_walk_ends(w, *m, fl, cur, next, gl);
            }
            fl = seq![cur] + fl;
        }
        av.set(cur as usize, false);
        cur = next;
    }
    proof {
        assert forall|i: int| 0 <= i < fl.len() implies #[trigger] free_at(w, *m, fl, i) by {
            assert(seen(w, *m, fl, cur, i));
        }
    }
    Ok(Ok((Ghost(fl), av)))
}

/// Checks that the volume is a committed state, all but what the pages in use hold; also which pages those are.
pub fn allocator<D: Disk>(vol: &mut Vol<D>) -> (r: Result<(Meta, Ghost<Seq<u64>>, Vec<bool>), Refused>)
    requires
        old(vol).inv(),
        !old(vol).dead(),
        old(vol).idle(),
        old(vol).lent() is None,
    ensures
        final(vol).lent() is None,
        final(vol).inv(),
        final(vol).faulty() == old(vol).faulty(),
        steps(old(vol).dev(), final(vol).dev(), any()),
        final(vol).cap() == old(vol).cap(),
        final(vol).flushes() == old(vol).flushes(),
        final(vol).since() == old(vol).since(),
        calls(old(vol).dev(), final(vol).dev()) <= settle_calls(old(vol).flushes(), old(vol).cap(), 1) + settle_calls(old(vol).flushes(), old(vol).cap(), old(vol).pgs().len()),
        r matches Ok((m, fl, av)) ==> {
            &&& !final(vol).dead()
            &&& final(vol).idle()
            &&& formed(final(vol).pgs(), m, fl@)
            &&& av@.len() == m.hwm
            &&& forall|x: u64| #[trigger] yes(av@, x) <==> used(m, fl@, x)
            &&& !old(vol).faulty() || is_formed(old(vol).pgs()) ==> forall|m: Media| #[trigger]
                old(vol).came_from(m) ==> final(vol).came_from(m)
        },
        is_formed(old(vol).pgs()) ==> {
            &&& atomic(old(vol).hist(), final(vol).hist(), trim(old(vol).pgs()), trim(old(vol).pgs()))
            &&& r is Ok ==> final(vol).pgs() == old(vol).pgs()
        },
        r matches Err(e) ==> forall|d: DiskState| #[trigger] fair(e, d),
        r is Err ==> old(vol).faulty() || !is_formed(old(vol).pgs()) || old(vol).cap() < 2,
{
    let ghost s = vol.pgs();
    let ghost (m0, f0) = choose|m: Meta, fl: Seq<u64>| #[trigger] formed(s, m, fl);
    proof {
        if is_formed(s) {
            lemma_formed_whole(s, m0, f0);
        }
    }
    proof {
        lemma_steps_refl(vol.dev(), any());
    }
    if vol.len() == 0 {
        return Err(Refused::Broken(0));
    }
    if let Err(e) = vol.settle(1) {
        return Err(unread(e));
    }
    let ghost v1 = *vol;
    assert(v1.pgs()[0] is Some);
    let d = match vol.read(0) {
        Ok(d) => d,
        Err(e) => return Err(unread(e)),
    };
    let m = Meta { head: get_le64(&d, 0), hwm: get_le64(&d, 8), root: get_le64(&d, 16) };
    let e = meta_of(&m);
    let ok = same(&d, &e);
    proof {
        if is_formed(s) {
            lemma_meta(m0);
            lemma_le64_inj(m.head, m0.head);
            lemma_le64_inj(m.hwm, m0.hwm);
            lemma_le64_inj(m.root, m0.root);
            assert(m == m0);
        }
    }
    if !ok || m.hwm < 1 || m.hwm > vol.len() as u64 {
        return Err(Refused::Broken(0));
    }
    let r = vol.settle(m.hwm as usize);
    proof {
        v1.lemma_dev();
        lemma_settle_calls(v1.flushes(), v1.cap(), m.hwm as nat, v1.pgs().len());
        lemma_steps_trans(old(vol).dev(), v1.dev(), vol.dev(), any());
        if is_formed(s) {
            dbspec::lift::lemma_atomic_trans(old(vol).hist(), v1.hist(), vol.hist(), trim(s), trim(s), trim(s));
        }
    }
    if let Err(e) = r {
        return Err(unread(e));
    }
    match free_list(vol, &m) {
        Err(e) => Err(unread(e)),
        Ok(Err(at)) => Err(Refused::Broken(at)),
        Ok(Ok((fl, av))) => {
            proof {
                let w = vol.pgs();
                assert(fills(v1.pgs(), w));
                assert(w[0] == Some(meta(m)));
                assert forall|x: u64| #[trigger] used(m, fl@, x) implies (w[x as int] matches Some(d) && d.len() == PAGE) by {}
            }
            Ok((m, fl, av))
        },
    }
}

} // verus!
