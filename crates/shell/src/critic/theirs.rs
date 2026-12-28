//! What `master::after_theirs` refuses (D3, RFC 9000 §10.2.2): after the client's CONNECTION_CLOSE a server sends one close and drains. It
//! may send that close again only if it had closed before it came to the client's, for an error in front of it in the packet that brought it: a
//! frame's own, or one that TLS or HTTP/3 finds in the bytes there.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::master::*;
use crate::theorem::*;
use quic::codes::*;
use quic::datagram::{SpecOutPacket, SpecPlain};
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_refused::rfc_h3_close;
#[allow(unused_imports)]
use tls::flight::Level;

verus! {

/// What the acts `a` begin with, they took in first.
proof fn lemma_in_start(h: Seq<Ev>, a: Seq<Act>, n: int)
    requires
        0 <= n <= a.len(),
    ensures
        frames_in(h, a.take(n)).len() <= frames_in(h, a).len(),
        forall|i: int| 0 <= i < frames_in(h, a.take(n)).len() ==> #[trigger] frames_in(h, a)[i] == frames_in(h, a.take(n))[i],
    decreases a.len(),
{
    if n == a.len() {
        assert(a.take(n) =~= a);
    } else {
        assert(a.drop_last().take(n) =~= a.take(n));
        lemma_in_start(h, a.drop_last(), n);
    }
}

proof fn lemma_has_close(fs: Seq<Fr>, i: int)
    requires
        0 <= i < fs.len(),
        fs[i].f is ConnectionClose,
    ensures
        last_close(fs) is Some,
    decreases fs.len(),
{
    if i < fs.len() - 1 {
        lemma_has_close(fs.drop_last(), i);
    }
}

proof fn lemma_close_place(fs: Seq<Fr>) -> (i: int)
    requires
        last_close(fs) is Some,
    ensures
        0 <= i < fs.len() && fs[i].f is ConnectionClose,
    decreases fs.len(),
{
    if fs.last().f is ConnectionClose {
        fs.len() - 1
    } else {
        lemma_close_place(fs.drop_last())
    }
}

/// The client's first close is the first frame of act `q`'s packet: nothing came before it in that packet, so nothing `broke_first`.
proof fn lemma_none_before(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, q: int, c: u64)
    requires
        0 <= q < a.len(),
        a[q] matches Act::Opened { p, .. } && p.frames.len() > 0 && p.frames[0] is ConnectionClose,
        last_close(frames_in(h, a.take(q))) is None,
    ensures
        !broke_first(h, cfg, l, a, c),
{
    hide(frame_closed);
    let (all, g) = (frames_in(h, a), frames_in(h, a.take(q)));
    let b = a.take(q + 1);
    assert(b.drop_last() =~= a.take(q) && b.last() == a[q]);
    assert(frames_in(h, b)[g.len() as int].f is ConnectionClose);
    lemma_in_start(h, a, q + 1);
    assert(all[g.len() as int] == frames_in(h, b)[g.len() as int]);
    assert forall|n: int, i: int| !#[trigger] before_theirs(h, cfg, l, a, n, i, c) by {
        if before_theirs(h, cfg, l, a, n, i, c) {
            assert(0 <= n < a.len() && frames_in(h, a.take(n)).len() <= i < all.len()) by {
                reveal(frame_closed);
            }
            if g.len() <= i {
                assert(all.take(i + 1)[g.len() as int] == all[g.len() as int]);
                lemma_has_close(all.take(i + 1), g.len() as int);
            }
            if n > q {
                assert(a.take(n).take(q + 1) =~= b);
                lemma_in_start(h, a.take(n), q + 1);
                assert(false);
            }
            let e = frames_in(h, a.take(n + 1));
            let j = lemma_close_place(e);
            if n < q {
                assert(a.take(q).take(n + 1) =~= a.take(n + 1));
                lemma_in_start(h, a.take(q), n + 1);
                assert(g[j] == e[j]);
                lemma_has_close(g, j);
            }
            assert(false);
        }
    }
}

/// So the first close is that one: nothing of its packet is in front of it.
#[verifier::spinoff_prover]
proof fn lemma_at_start(h: Seq<Ev>, a: Seq<Act>, q: int, n: int, j: int)
    requires
        0 <= q < a.len(),
        a[q] matches Act::Opened { p, .. } && p.frames.len() > 0 && p.frames[0] is ConnectionClose,
        last_close(frames_in(h, a.take(q))) is None,
        theirs_at(h, a, n, j),
    ensures
        n == q,
        frames_in(h, a.take(n + 1)).take(j) == frames_in(h, a.take(q)),
{
    let g = frames_in(h, a.take(q));
    let b = a.take(q + 1);
    let e = frames_in(h, a.take(n + 1));
    assert(b.drop_last() =~= a.take(q) && b.last() == a[q]);
    assert(frames_in(h, b)[g.len() as int].f is ConnectionClose);
    if n < q {
        assert(a.take(q).take(n + 1) =~= a.take(n + 1));
        lemma_in_start(h, a.take(q), n + 1);
        assert(g[j] == e[j]);
        lemma_has_close(g, j);
        assert(false);
    }
    if n > q {
        assert(a.take(n + 1).take(q + 1) =~= b);
        lemma_in_start(h, a.take(n + 1), q + 1);
        assert(a.take(n).take(q + 1) =~= b);
        lemma_in_start(h, a.take(n), q + 1);
        assert(e.take(j)[g.len() as int] == frames_in(h, b)[g.len() as int]);
        lemma_has_close(e.take(j), g.len() as int);
        assert(false);
    }
    assert(a.take(n + 1) =~= b);
    lemma_in_start(h, a.take(n + 1), q);
    assert(a.take(n + 1).take(q) =~= a.take(q));
    if j > g.len() {
        assert(e.take(j)[g.len() as int] == e[g.len() as int]);
        lemma_has_close(e.take(j), g.len() as int);
        assert(false);
    }
    assert(e.take(j) =~= g);
}

/// Nor did TLS or HTTP/3 stop for anything in front of it.
#[verifier::spinoff_prover]
proof fn lemma_none_stopped(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, q: int, c: u64)
    requires
        0 <= q < a.len(),
        a[q] matches Act::Opened { p, .. } && p.frames.len() > 0 && p.frames[0] is ConnectionClose,
        last_close(frames_in(h, a.take(q))) is None,
    ensures
        !tls_stopped_first(h, cfg, l, a, c),
        !h3_stopped_first(h, l, a, c),
{
    hide(tls);
    hide(rfc_h3_close);
    reveal(tls_stopped_first);
    reveal(h3_stopped_first);
    if tls_stopped_first(h, cfg, l, a, c) {
        let (n, j) = choose|n: int, j: int| #[trigger] tls_stop_at(h, cfg, l, a, n, j, c);
        lemma_at_start(h, a, q, n, j);
        let lv = choose|lv: Level| #[trigger] tls_fed(a, lv) > in_order_of(crypto_chunks(frames_in(h, a.take(n)), kind_at(lv))).len();
        assert(tls_fed(a, lv) <= in_order_of(crypto_chunks(frames_in(h, a.take(n + 1)).take(j), kind_at(lv))).len());
        assert(false);
    }
    if h3_stopped_first(h, l, a, c) {
        let (n, j, id) = choose|n: int, j: int, id: u64| #[trigger] h3_stop_at(h, l, a, n, j, id, c);
        lemma_at_start(h, a, q, n, j);
        assert(h3_read(a, id).0 <= bytes_in(frames_in(h, a.take(n + 1)).take(j), id).len());
        assert(false);
    }
}

/// Of a life that `theirs_last` accepts.
#[verifier::spinoff_prover]
proof fn lemma_none_again(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: int, n: int, m: int, x: int)
    requires
        theirs_last(h, cfg, l),
        0 <= q < n < l.acts.len(),
        l.acts[q] matches Act::Opened { p, .. } && p.frames.len() > 0 && p.frames[0] is ConnectionClose,
        last_close(frames_in(h, l.acts.take(q))) is None,
        closed_by_us(h, l.acts.take(n)) is Some,
        l.acts[n] matches Act::Sent { ps, .. } && 0 <= m < ps.len() && 0 <= x < ps[m].frames.len() && ps[m].frames[x] is ConnectionClose,
    ensures
        false,
{
    hide(broke_first);
    hide(close_in_front);
    let a = l.acts.take(n);
    let ps = l.acts[n]->Sent_ps;
    assert(a.take(q) =~= l.acts.take(q) && a[q] == l.acts[q]);
    let b = a.take(q + 1);
    assert(b.drop_last() =~= a.take(q) && b.last() == a[q]);
    let i = frames_in(h, a.take(q)).len() as int;
    assert(frames_in(h, b)[i].f is ConnectionClose);
    lemma_in_start(h, a, q + 1);
    assert(frames_in(h, a)[i] == frames_in(h, b)[i]);
    lemma_has_close(frames_in(h, a), i);
    crate::theirs::lemma_again_named(h, cfg, l, n, a, ps, m, x);
    let c = ps[m].frames[x]->ConnectionClose_error_code;
    let app = ps[m].frames[x]->ConnectionClose_app;
    reveal(close_in_front);
    lemma_none_before(h, cfg, l, a, q, c);
    lemma_none_stopped(h, cfg, l, a, q, c);
    if !app && !(ps[m].kind is OneRtt) && c == APPLICATION_ERROR && !broke_first(h, cfg, l, a, c) && !tls_stopped_first(h, cfg, l, a, c) {
        let y = choose|y: u64| #[trigger] h3_stopped_first(h, l, a, y);
        lemma_none_stopped(h, cfg, l, a, q, y);
    }
}

/// The client closed in a packet that began with its CONNECTION_CLOSE, act `q`; whatever came after that, and with whatever error, a server that
/// sends a second close, act `n`, is refused. The rule was that the close be `in_error`, which said nothing of when the error came
/// (docs/rca/2026-12-26-reason-after-the-close.md).
#[verifier::spinoff_prover]
pub proof fn lemma_error_after_theirs_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, k: int, q: int, n: int, m: int, x: int)
    requires
        0 <= k < ls.len(),
        0 <= q < n < ls[k].acts.len(),
        ls[k].acts[q] matches Act::Opened { p, .. } && p.frames.len() > 0 && p.frames[0] is ConnectionClose,
        last_close(frames_in(h, ls[k].acts.take(q))) is None,
        closed_by_us(h, ls[k].acts.take(n)) is Some,
        ls[k].acts[n] matches Act::Sent { ps, .. } && 0 <= m < ps.len() && 0 <= x < ps[m].frames.len() && ps[m].frames[x] is ConnectionClose,
    ensures
        !accounts_proved(h, cfg, ls),
{
    if theirs_last(h, cfg, ls[k]) {
        lemma_none_again(h, cfg, ls[k], q, n, m, x);
    }
}

/// There is one first close of the client's.
#[verifier::spinoff_prover]
proof fn lemma_theirs_one(h: Seq<Ev>, a: Seq<Act>, n: int, j: int, n2: int, j2: int)
    requires
        theirs_at(h, a, n, j),
        theirs_at(h, a, n2, j2),
    ensures
        n2 == n,
        j2 == j,
{
    let (e, e2) = (frames_in(h, a.take(n + 1)), frames_in(h, a.take(n2 + 1)));
    if n2 < n {
        assert(a.take(n).take(n2 + 1) =~= a.take(n2 + 1));
        lemma_in_start(h, a.take(n), n2 + 1);
        assert(a.take(n + 1).take(n2 + 1) =~= a.take(n2 + 1));
        lemma_in_start(h, a.take(n + 1), n2 + 1);
        assert(e.take(j)[j2] == e2[j2]);
        lemma_has_close(e.take(j), j2);
        assert(false);
    }
    if n < n2 {
        assert(a.take(n2).take(n + 1) =~= a.take(n + 1));
        lemma_in_start(h, a.take(n2), n + 1);
        assert(a.take(n2 + 1).take(n + 1) =~= a.take(n + 1));
        lemma_in_start(h, a.take(n2 + 1), n + 1);
        assert(e2.take(j2)[j] == e[j]);
        lemma_has_close(e2.take(j2), j);
        assert(false);
    }
    if j2 < j {
        assert(e.take(j)[j2] == e[j2]);
        lemma_has_close(e.take(j), j2);
    }
    if j < j2 {
        assert(e2.take(j2)[j] == e[j]);
        lemma_has_close(e2.take(j2), j);
    }
}

/// TLS stopped for nothing in front of the client's close if it was handed a byte that is not there.
#[verifier::spinoff_prover]
proof fn lemma_tls_not_past(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, q: int, j: int, lv: Level, y: u64)
    requires
        theirs_at(h, a, q, j),
        tls_fed(a, lv) > in_order_of(crypto_chunks(frames_in(h, a.take(q + 1)).take(j), kind_at(lv))).len(),
    ensures
        !tls_stopped_first(h, cfg, l, a, y),
{
    hide(tls);
    hide(theirs_at);
    if tls_stopped_first(h, cfg, l, a, y) {
        reveal(tls_stopped_first);
        let (n2, j2) = choose|n2: int, j2: int| #[trigger] tls_stop_at(h, cfg, l, a, n2, j2, y);
        assert(theirs_at(h, a, n2, j2));
        lemma_theirs_one(h, a, q, j, n2, j2);
        assert(tls_fed(a, lv) <= in_order_of(crypto_chunks(frames_in(h, a.take(q + 1)).take(j), kind_at(lv))).len());
    }
}

/// So of HTTP/3 and a byte of a stream.
#[verifier::spinoff_prover]
proof fn lemma_h3_not_past(h: Seq<Ev>, l: Life, a: Seq<Act>, q: int, j: int, id: u64, y: u64)
    requires
        theirs_at(h, a, q, j),
        h3_read(a, id).0 > bytes_in(frames_in(h, a.take(q + 1)).take(j), id).len(),
    ensures
        !h3_stopped_first(h, l, a, y),
{
    hide(rfc_h3_close);
    hide(theirs_at);
    if h3_stopped_first(h, l, a, y) {
        reveal(h3_stopped_first);
        let (n2, j2, i2) = choose|n2: int, j2: int, i2: u64| #[trigger] h3_stop_at(h, l, a, n2, j2, i2, y);
        assert(theirs_at(h, a, n2, j2));
        lemma_theirs_one(h, a, q, j, n2, j2);
        assert(h3_read(a, id).0 <= bytes_in(frames_in(h, a.take(n2 + 1)).take(j2), id).len());
    }
}

/// Of a life that `theirs_last` accepts.
#[verifier::spinoff_prover]
proof fn lemma_none_past(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: int, j: int, lv: Level, id: u64, n: int, m: int, x: int)
    requires
        theirs_last(h, cfg, l),
        0 <= n < l.acts.len(),
        theirs_at(h, l.acts.take(n), q, j),
        tls_fed(l.acts.take(n), lv) > in_order_of(crypto_chunks(frames_in(h, l.acts.take(n).take(q + 1)).take(j), kind_at(lv))).len(),
        h3_read(l.acts.take(n), id).0 > bytes_in(frames_in(h, l.acts.take(n).take(q + 1)).take(j), id).len(),
        forall|c: u64| !#[trigger] broke_first(h, cfg, l, l.acts.take(n), c),
        last_close(frames_in(h, l.acts.take(n))) is Some,
        closed_by_us(h, l.acts.take(n)) is Some,
        l.acts[n] matches Act::Sent { ps, .. } && 0 <= m < ps.len() && 0 <= x < ps[m].frames.len() && ps[m].frames[x] is ConnectionClose,
    ensures
        false,
{
    hide(broke_first);
    hide(theirs_at);
    hide(close_in_front);
    let a = l.acts.take(n);
    let ps = l.acts[n]->Sent_ps;
    assert(a.take(q + 1) =~= l.acts.take(n).take(q + 1));
    crate::theirs::lemma_again_named(h, cfg, l, n, a, ps, m, x);
    let c = ps[m].frames[x]->ConnectionClose_error_code;
    reveal(close_in_front);
    assert forall|y: u64| !tls_stopped_first(h, cfg, l, a, y) && !#[trigger] h3_stopped_first(h, l, a, y) by {
        lemma_tls_not_past(h, cfg, l, a, q, j, lv, y);
        lemma_h3_not_past(h, l, a, q, j, id, y);
    }
    lemma_tls_not_past(h, cfg, l, a, q, j, lv, c);
    lemma_h3_not_past(h, l, a, q, j, id, c);
}

/// Bytes behind the client's close are no reason: TLS was handed some, and HTTP/3 read some, that are not in front of it (in the packet of act
/// `q`, the close frame `j`), and no frame of that packet ended the connection before it. A second close, act `n`, is refused.
#[verifier::spinoff_prover]
pub proof fn lemma_read_past_theirs_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, k: int, q: int, j: int, lv: Level, id: u64, n: int, m: int,
    x: int)
    requires
        0 <= k < ls.len(),
        0 <= n < ls[k].acts.len(),
        theirs_at(h, ls[k].acts.take(n), q, j),
        tls_fed(ls[k].acts.take(n), lv) > in_order_of(crypto_chunks(frames_in(h, ls[k].acts.take(n).take(q + 1)).take(j), kind_at(lv))).len(),
        h3_read(ls[k].acts.take(n), id).0 > bytes_in(frames_in(h, ls[k].acts.take(n).take(q + 1)).take(j), id).len(),
        forall|c: u64| !#[trigger] broke_first(h, cfg, ls[k], ls[k].acts.take(n), c),
        last_close(frames_in(h, ls[k].acts.take(n))) is Some,
        closed_by_us(h, ls[k].acts.take(n)) is Some,
        ls[k].acts[n] matches Act::Sent { ps, .. } && 0 <= m < ps.len() && 0 <= x < ps[m].frames.len() && ps[m].frames[x] is ConnectionClose,
    ensures
        !accounts_proved(h, cfg, ls),
{
    if theirs_last(h, cfg, ls[k]) {
        lemma_none_past(h, cfg, ls[k], q, j, lv, id, n, m, x);
    }
}

pub open spec fn one_close(app: bool, c: u64) -> SpecFrame {
    SpecFrame::ConnectionClose { app, error_code: c, frame_type: 0, reason: Seq::empty() }
}

/// Four acts: a clean close of the client's; a later packet that retires a connection ID it never had, a PROTOCOL_VIOLATION (RFC 9000 §19.16); and
/// PROTOCOL_VIOLATION sent twice, in the datagrams `x` and `y`.
pub open spec fn twice(at: int, p: SpecPlain, s: SpecOutPacket, x: int, y: int) -> Seq<Act> {
    let ps = seq![SpecOutPacket { frames: seq![one_close(false, PROTOCOL_VIOLATION)], ..s }];
    seq![
        Act::Opened { at, off: 0, gen: 0, seen: 0, p: SpecPlain { frames: seq![one_close(false, NO_ERROR)], ..p } },
        Act::Opened { at, off: 0, gen: 0, seen: 1, p: SpecPlain { frames: seq![SpecFrame::RetireConnectionId(9)], ..p } },
        Act::Sent { at: x, ps, gens: seq![0] },
        Act::Sent { at: y, ps, gens: seq![0] },
    ]
}

/// The history that the old rule let through: the second packet does break a rule with that code, and the close sent again is `in_error`.
#[verifier::spinoff_prover]
pub proof fn lemma_reason_too_late_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, p: SpecPlain, s: SpecOutPacket, x: int, y: int)
    requires
        l.acts == twice(at, p, s, x, y),
    ensures
        act_broken(h, cfg, l.acts, 1, PROTOCOL_VIOLATION),
        closed_by_us(h, l.acts.take(3)) is Some && in_error(l.acts[3]->Sent_ps),
        !accounts_proved(h, cfg, seq![l]),
{
    let a = l.acts;
    let c = one_close(false, PROTOCOL_VIOLATION);
    assert(a.take(0) =~= Seq::<Act>::empty());
    assert(a.take(2).drop_last() =~= a.take(1) && a.take(1).drop_last() =~= a.take(0));
    let (g, all) = (frames_in(h, a.take(1)), frames_in(h, a.take(2)));
    assert(frames_out(h, a.take(0)) =~= Seq::empty());
    assert(frames_out(h, a.take(1)) =~= Seq::empty());
    assert(all.len() == g.len() + 1 && all[g.len() as int].f == SpecFrame::RetireConnectionId(9));
    assert(frame_broken(cfg, first_scid(a).len() == 0, all.take(g.len() as int), frames_out(h, a.take(1)), all[g.len() as int], PROTOCOL_VIOLATION));
    assert(closed_by_us(h, a.take(3)) is Some) by {
        let ps = a[2]->Sent_ps;
        assert(a.take(3).last() == a[2] && ps.len() == 1 && ps.last().frames[0] == c);
        let fs = frames_of(0, arbitrary(), ps);
        assert(frames_of(0, arbitrary(), ps.drop_last()).len() == 0) by {
            assert(ps.drop_last().len() == 0);
        }
        assert(ps.last().frames.len() == 1);
        assert(fs.len() == 1);
        assert(fs.last().f == ps.last().frames[0]);
    }
    assert(a[3]->Sent_ps[0].frames[0] == c);
    lemma_error_after_theirs_rejects(h, cfg, seq![l], 0, 0, 3, 0, 0);
}

/// The breach: the server takes the client's close in, reads its clock, and only then has TLS stop. Such a server drained in
/// silence and answered a turn later (RFC 9000 §10.2.2): that stop excuses nothing.
pub proof fn lemma_late_tls_stop_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, t: int, j: int, c: u64)
    requires
        0 <= n < t < a.len() && a[t] is Tick,
        forall|m: int| n < m <= t ==> (#[trigger] tls(h, cfg, l, a.take(m))).2 != Some(c),
    ensures
        !tls_stop_at(h, cfg, l, a, n, j, c),
{
    hide(tls);
}

/// ... and of HTTP/3, which reads the stream only after the clock read.
pub proof fn lemma_late_h3_stop_rejects(h: Seq<Ev>, l: Life, a: Seq<Act>, n: int, t: int, j: int, id: u64, c: u64)
    requires
        0 <= n < t < a.len() && a[t] is Tick,
        forall|m: int| n < m <= t ==> #[trigger] h3_read(a.take(m), id) != h3_read(a, id),
    ensures
        !h3_stop_at(h, l, a, n, j, id, c),
{
    hide(rfc_h3_close);
}

} // verus!
