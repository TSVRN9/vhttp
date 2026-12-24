//! What `master::close_last` refuses: anything but the close after a close, and another code.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::master::*;
use crate::theorem::*;
use quic::datagram::SpecOutPacket;
use quic::frame::SpecFrame;

verus! {

/// A life that sent one datagram at most, act `n`.
pub proof fn lemma_one_datagram(l: Life, n: int)
    requires
        forall|i: int| 0 <= i < l.acts.len() && #[trigger] l.acts[i] is Sent ==> i == n,
    ensures
        close_last(l),
{
}

proof fn lemma_last_close(fs: Seq<Fr>, i: int)
    requires
        0 <= i < fs.len(),
        fs[i].f is ConnectionClose,
    ensures
        last_close(fs) is Some,
    decreases fs.len(),
{
    if i < fs.len() - 1 {
        assert(fs.drop_last()[i] == fs[i]);
        lemma_last_close(fs.drop_last(), i);
    }
}

proof fn lemma_frame_there(now: u64, to: Addr, ps: Seq<SpecOutPacket>, m: int, x: int) -> (i: int)
    requires
        0 <= m < ps.len(),
        0 <= x < ps[m].frames.len(),
    ensures
        0 <= i < frames_of(now, to, ps).len(),
        frames_of(now, to, ps)[i].f == ps[m].frames[x],
    decreases ps.len(),
{
    let p = frames_of(now, to, ps.drop_last());
    if m == ps.len() - 1 {
        p.len() + x
    } else {
        assert(ps.drop_last()[m] == ps[m]);
        lemma_frame_there(now, to, ps.drop_last(), m, x)
    }
}

/// A close sent is one that `closed_by_us` reads.
pub proof fn lemma_closed_seen(h: Seq<Ev>, a: Seq<Act>, i: int)
    requires
        0 <= i < a.len(),
        a[i] is Sent && has_close(a[i]->Sent_ps),
    ensures
        closed_by_us(h, a) is Some,
    decreases a.len(),
{
    if i < a.len() - 1 {
        assert(a.drop_last()[i] == a[i]);
        lemma_closed_seen(h, a.drop_last(), i);
    } else {
        let ps = a[i]->Sent_ps;
        let (m, x) = choose|m: int, x: int| 0 <= m < ps.len() && 0 <= x < ps[m].frames.len() && #[trigger] ps[m].frames[x] is ConnectionClose;
        let y = lemma_frame_there(0, arbitrary(), ps, m, x);
        lemma_last_close(frames_of(0, arbitrary(), ps), y);
    }
}

/// A life that had not closed before its last datagram, act `n` or sooner.
pub proof fn lemma_open_last(h: Seq<Ev>, l: Life, n: int)
    requires
        0 <= n <= l.acts.len(),
        closed_by_us(h, l.acts.take(n)) is None,
        forall|i: int| n < i < l.acts.len() ==> !(#[trigger] l.acts[i] is Sent),
    ensures
        close_last(l),
{
    assert forall|i: int, j: int| #![trigger l.acts[i], l.acts[j]] 0 <= i < j < l.acts.len() && l.acts[i] is Sent && l.acts[j] is Sent && has_close(
        l.acts[i]->Sent_ps) implies close_again(l.acts[i]->Sent_ps, l.acts[j]->Sent_ps) by {
        assert(l.acts.take(n)[i] == l.acts[i]);
        lemma_closed_seen(h, l.acts.take(n), i);
    }
}

/// A connection that sent a CONNECTION_CLOSE (act `i`) and later a frame that is none (act `k`) is refused.
pub proof fn lemma_data_after_close_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, i: int, k: int, m: int, x: int, n: int, y: int)
    requires
        0 <= j < ls.len(),
        0 <= i < k < ls[j].acts.len(),
        ls[j].acts[i] is Sent && ls[j].acts[k] is Sent,
        0 <= m < ls[j].acts[i]->Sent_ps.len() && 0 <= x < ls[j].acts[i]->Sent_ps[m].frames.len(),
        ls[j].acts[i]->Sent_ps[m].frames[x] is ConnectionClose,
        0 <= n < ls[j].acts[k]->Sent_ps.len() && 0 <= y < ls[j].acts[k]->Sent_ps[n].frames.len(),
        !(ls[j].acts[k]->Sent_ps[n].frames[y] is ConnectionClose),
    ensures
        !accounts_proved(h, cfg, ls),
{
    if close_last(ls[j]) {
        assert(has_close(ls[j].acts[i]->Sent_ps));
        assert(close_again(ls[j].acts[i]->Sent_ps, ls[j].acts[k]->Sent_ps));
    }
}

/// And one whose second close, in a packet of the same kind, has another code.
pub proof fn lemma_other_close_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, i: int, k: int, m: int, x: int, n: int, y: int)
    requires
        0 <= j < ls.len(),
        0 <= i < k < ls[j].acts.len(),
        ls[j].acts[i] is Sent && ls[j].acts[k] is Sent,
        0 <= m < ls[j].acts[i]->Sent_ps.len() && 0 <= x < ls[j].acts[i]->Sent_ps[m].frames.len(),
        ls[j].acts[i]->Sent_ps[m].frames[x] is ConnectionClose,
        0 <= n < ls[j].acts[k]->Sent_ps.len() && 0 <= y < ls[j].acts[k]->Sent_ps[n].frames.len(),
        ls[j].acts[k]->Sent_ps[n].kind == ls[j].acts[i]->Sent_ps[m].kind,
        !same_close(ls[j].acts[i]->Sent_ps[m].frames[x], ls[j].acts[k]->Sent_ps[n].frames[y]),
    ensures
        !accounts_proved(h, cfg, ls),
{
    if close_last(ls[j]) {
        assert(has_close(ls[j].acts[i]->Sent_ps));
        assert(close_again(ls[j].acts[i]->Sent_ps, ls[j].acts[k]->Sent_ps));
    }
}

} // verus!
