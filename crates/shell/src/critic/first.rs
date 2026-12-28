//! What `master::closes_first` refuses (D1, RFC 9000 §11): a close with another code than a refused packet's; and a close for a later
//! frame, or for HTTP/3's own reasons, when an earlier frame had to end the connection. And two kinds of life that have it: one that sent no
//! close, and one that took in only frames that end nothing.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::critic::shut::*;
use crate::master::*;
use crate::outs::*;
use crate::theorem::*;
use quic::codes::CONNECTION_ID_LIMIT_ERROR;
use quic::frame::SpecFrame;

verus! {

/// No close of the life was sent while the client let so many of its IDs wait to be retired that a server may close for it (RFC 9000 §5.1.2).
#[verifier::opaque]
pub open spec fn none_piled(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    forall|i: int| 0 <= i < l.acts.len() && (#[trigger] l.acts[i]) is Sent && has_close(l.acts[i]->Sent_ps) ==> !may_close(
        h, cfg, l, l.acts.take(i), false, CONNECTION_ID_LIMIT_ERROR)
}

/// A life that sent no CONNECTION_CLOSE before act `n`, nor in it, nor any datagram after.
pub proof fn lemma_open_first(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int)
    requires
        0 <= n <= l.acts.len(),
        closed_by_us(h, l.acts.take(n)) is None,
        n < l.acts.len() && l.acts[n] is Sent ==> !has_close(l.acts[n]->Sent_ps),
        forall|i: int| n < i < l.acts.len() ==> !(#[trigger] l.acts[i] is Sent),
    ensures
        closes_first(h, cfg, l),
        none_piled(h, cfg, l),
        closes_quiet(h, cfg, l),
{
    hide(first_ended);
    assert(closes_quiet(h, cfg, l)) by {
        assert forall|i: int| 0 <= i < l.acts.len() implies ((#[trigger] l.acts[i]) matches Act::Sent { ps, .. } ==> !says_no_error(ps)) by {
            if l.acts[i] is Sent && says_no_error(l.acts[i]->Sent_ps) {
                reveal(says_no_error);
                assert(has_close(l.acts[i]->Sent_ps));
                assert(l.acts.take(n)[i] == l.acts[i]);
                lemma_closed_seen(h, l.acts.take(n), i);
            }
        }
        reveal(closes_quiet);
    }
    assert(none_piled(h, cfg, l)) by {
        reveal(none_piled);
        assert forall|i: int| 0 <= i < l.acts.len() && (#[trigger] l.acts[i]) is Sent implies !has_close(l.acts[i]->Sent_ps) by {
            if has_close(l.acts[i]->Sent_ps) {
                assert(l.acts.take(n)[i] == l.acts[i]);
                lemma_closed_seen(h, l.acts.take(n), i);
            }
        }
    }
    assert forall|i: int| 0 <= i < l.acts.len() implies ((#[trigger] l.acts[i]) matches Act::Sent { ps, .. } ==> dgram_first(
        h, cfg, l, l.acts.take(i), ps)) by {
        if l.acts[i] is Sent && has_close(l.acts[i]->Sent_ps) {
            assert(l.acts.take(n)[i] == l.acts[i]);
            lemma_closed_seen(h, l.acts.take(n), i);
        }
    }
}

/// A life that sent no close of HTTP/3's says H3_NO_ERROR nowhere.
pub proof fn lemma_unsaid_quiet(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        forall|i: int, m: int, x: int| 0 <= i < l.acts.len() && l.acts[i] is Sent && 0 <= m < l.acts[i]->Sent_ps.len() && 0 <= x
            < l.acts[i]->Sent_ps[m].frames.len() ==> !(#[trigger] l.acts[i]->Sent_ps[m].frames[x] matches SpecFrame::ConnectionClose { app, .. } && app),
    ensures
        closes_quiet(h, cfg, l),
{
    reveal(closes_quiet);
    assert forall|i: int| 0 <= i < l.acts.len() implies ((#[trigger] l.acts[i]) matches Act::Sent { ps, .. } ==> !says_no_error(ps)) by {
        if l.acts[i] is Sent && says_no_error(l.acts[i]->Sent_ps) {
            reveal(says_no_error);
        }
    }
}

/// Every frame the life took in is a CRYPTO, PADDING or PING frame, and no packet was refused.
pub open spec fn only_hello(l: Life) -> bool {
    &&& forall|i: int| 0 <= i < l.acts.len() ==> !(#[trigger] l.acts[i] is Refused)
    &&& forall|i: int, x: int| #![trigger l.acts[i]->Opened_p.frames[x]] 0 <= i < l.acts.len() && l.acts[i] is Opened && 0 <= x < l.acts[i]->Opened_p.frames.len() ==> {
        ||| l.acts[i]->Opened_p.frames[x] is Crypto
        ||| l.acts[i]->Opened_p.frames[x] is Padding
        ||| l.acts[i]->Opened_p.frames[x] is Ping
    }
}

/// None of them told us to retire an ID.
#[verifier::spinoff_prover]
proof fn lemma_hello_unpiled(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        only_hello(l),
    ensures
        none_piled(h, cfg, l),
{
    reveal(none_piled);
    assert forall|i: int| 0 <= i < l.acts.len() && (#[trigger] l.acts[i]) is Sent implies !may_close(
        h, cfg, l, l.acts.take(i), false, CONNECTION_ID_LIMIT_ERROR) by {
        let a = l.acts.take(i);
        lemma_hello_frames(h, l, i);
        let x = told_seqs(frames_in(h, a)).filter(|q: int| !retire_acked(h, a, q as u64));
        assert(x =~= Set::empty());
    }
}

proof fn lemma_hello_frames(h: Seq<Ev>, l: Life, n: int)
    requires
        only_hello(l),
        0 <= n <= l.acts.len(),
    ensures
        forall|m: int| 0 <= m < frames_in(h, l.acts.take(n)).len() ==> !((#[trigger] frames_in(h, l.acts.take(n))[m]).f is NewConnectionId),
    decreases n,
{
    let a = l.acts.take(n);
    if n > 0 {
        lemma_hello_frames(h, l, n - 1);
        assert(a.drop_last() =~= l.acts.take(n - 1) && a.last() == l.acts[n - 1]);
        let (g, all) = (frames_in(h, a.drop_last()), frames_in(h, a));
        assert forall|m: int| 0 <= m < all.len() implies !((#[trigger] all[m]).f is NewConnectionId) by {
            if m < g.len() {
                assert(all[m] == g[m]);
            } else {
                assert(all[m].f == l.acts[n - 1]->Opened_p.frames[m - g.len()]);
            }
        }
    }
}

/// None of them had to end the connection.
pub proof fn lemma_hello_first(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        only_hello(l),
    ensures
        closes_first(h, cfg, l),
        none_piled(h, cfg, l),
{
    lemma_hello_unpiled(h, cfg, l);
    assert forall|i: int| 0 <= i < l.acts.len() implies ((#[trigger] l.acts[i]) matches Act::Sent { ps, .. } ==> dgram_first(
        h, cfg, l, l.acts.take(i), ps)) by {
        let a = l.acts.take(i);
        assert forall|n: int| !#[trigger] act_ends(h, cfg, a, n) by {
            if act_ends(h, cfg, a, n) {
                let (g, all) = (frames_in(h, a.take(n)), frames_in(h, a.take(n + 1)));
                assert(a.take(n + 1).drop_last() =~= a.take(n) && a.take(n + 1).last() == a[n]);
                let k = choose|k: int| g.len() <= k < all.len() && frame_ends(cfg, first_scid(a).len() == 0, all.take(k), frames_out(h, a.take(n)), #[trigger] all[k]);
                assert(a[n] == l.acts[n]);
                assert(all[k].f == l.acts[n]->Opened_p.frames[k - g.len()]);
            }
        }
    }
}

/// Act `k` took in a packet whose frame `i0` (of all received by `a`) had to end the connection, and neither that frame nor one before it in
/// the packet gives the code `c`.
#[verifier::opaque]
pub open spec fn let_by(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: int, i0: int, c: u64) -> bool {
    let (all, g, s) = (frames_in(h, a), frames_in(h, a.take(k)), frames_out(h, a.take(k)));
    &&& act_ends(h, cfg, a, k)
    &&& g.len() <= i0 < all.len() && frame_ends(cfg, first_scid(a).len() == 0, all.take(i0), s, all[i0])
    &&& forall|i: int| g.len() <= i <= i0 ==> !#[trigger] frame_why(cfg, l.tp, first_scid(a), a[k]->Opened_p.dcid, all.take(i), s, all[i], c)
}

#[verifier::spinoff_prover]
proof fn lemma_not_for(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: int, i0: int, c: u64, y: int, i: int)
    requires
        let_by(h, cfg, l, a, k, i0, c),
    ensures
        !frame_closed(h, cfg, l, a, y, i, c),
{
    hide(frame_ends);
    hide(frame_why);
    hide(act_ends);
    hide(frames_in);
    hide(frames_out);
    reveal(let_by);
    if frame_closed(h, cfg, l, a, y, i, c) {
        assert(y == k);
        let (all, s) = (frames_in(h, a), frames_out(h, a.take(k)));
        assert(frame_why(cfg, l.tp, first_scid(a), a[k]->Opened_p.dcid, all.take(i), s, all[i], c));
        assert(i > i0);
        assert(!frame_ends(cfg, first_scid(a).len() == 0, all.take(i0), s, all[i0]));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_not_first(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: int, i0: int, c: u64)
    requires
        let_by(h, cfg, l, a, k, i0, c),
    ensures
        !first_ended(h, cfg, l, a, false, c),
{
    hide(frame_closed);
    hide(act_ends);
    assert(act_ends(h, cfg, a, k)) by {
        reveal(let_by);
    }
    assert forall|y: int, i: int| !#[trigger] frame_closed(h, cfg, l, a, y, i, c) by {
        lemma_not_for(h, cfg, l, a, k, i0, c, y, i);
    }
}

/// Frame `x` of packet `m` that act `n` of a `closes_first` life sent.
#[verifier::spinoff_prover]
proof fn lemma_first_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int, m: int, x: int)
    requires
        closes_first(h, cfg, l),
        0 <= n < l.acts.len(),
        l.acts[n] matches Act::Sent { ps, .. } && 0 <= m < ps.len() && 0 <= x < ps[m].frames.len(),
    ensures
        l.acts[n]->Sent_ps[m].frames[x] matches SpecFrame::ConnectionClose { app, error_code, .. } ==> first_ended(h, cfg, l, l.acts.take(n), app, error_code),
{
    hide(first_ended);
    let ps = l.acts[n]->Sent_ps;
    assert(dgram_first(h, cfg, l, l.acts.take(n), ps));
    let f = ps[m].frames[x];
}

/// A transport close with `c`, after whatever came later, is then refused.
#[verifier::spinoff_prover]
pub proof fn lemma_let_by_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, n: int, m: int, x: int, k: int, i0: int, c: u64)
    requires
        0 <= j < ls.len(),
        0 <= n < ls[j].acts.len(),
        ls[j].acts[n] matches Act::Sent { ps, .. } && 0 <= m < ps.len() && 0 <= x < ps[m].frames.len() && (ps[m].frames[x]
            matches SpecFrame::ConnectionClose { app, error_code, .. } && !app && error_code == c),
        let_by(h, cfg, ls[j], ls[j].acts.take(n), k, i0, c),
    ensures
        !accounts_proved(h, cfg, ls),
{
    lemma_not_first(h, cfg, ls[j], ls[j].acts.take(n), k, i0, c);
    if closes_first(h, cfg, ls[j]) {
        lemma_first_at(h, cfg, ls[j], n, m, x);
        assert(ls[j].acts[n]->Sent_ps[m].frames[x] is ConnectionClose);
    }
}

/// HTTP/3's close after a frame that had to end the connection is refused.
pub proof fn lemma_app_let_by_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, n: int, m: int, x: int, k: int)
    requires
        0 <= j < ls.len(),
        0 <= n < ls[j].acts.len(),
        ls[j].acts[n] matches Act::Sent { ps, .. } && 0 <= m < ps.len() && 0 <= x < ps[m].frames.len() && (ps[m].frames[x]
            matches SpecFrame::ConnectionClose { app, .. } && app),
        act_ends(h, cfg, ls[j].acts.take(n), k),
    ensures
        !accounts_proved(h, cfg, ls),
{
    hide(act_ends);
    if closes_first(h, cfg, ls[j]) {
        let ps = ls[j].acts[n]->Sent_ps;
        assert(dgram_first(h, cfg, ls[j], ls[j].acts.take(n), ps));
        assert(ps[m].frames[x] is ConnectionClose);
    }
}

/// A close after a packet refused, act `k`, with another code than that packet's or as HTTP/3's own, is refused.
pub proof fn lemma_refused_by_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, n: int, m: int, x: int, k: int)
    requires
        0 <= j < ls.len(),
        0 <= k < n < ls[j].acts.len(),
        ls[j].acts[n] matches Act::Sent { ps, .. } && 0 <= m < ps.len() && 0 <= x < ps[m].frames.len() && (ps[m].frames[x]
            matches SpecFrame::ConnectionClose { app, error_code, .. } && (app || (ls[j].acts[k] matches Act::Refused { code, .. } && code != error_code))),
        ls[j].acts[k] is Refused,
    ensures
        !accounts_proved(h, cfg, ls),
{
    hide(first_ended);
    if closes_first(h, cfg, ls[j]) {
        let ps = ls[j].acts[n]->Sent_ps;
        assert(dgram_first(h, cfg, ls[j], ls[j].acts.take(n), ps));
        assert(ps[m].frames[x] is ConnectionClose);
        assert(ls[j].acts.take(n)[k] == ls[j].acts[k]);
    }
}

} // verus!
