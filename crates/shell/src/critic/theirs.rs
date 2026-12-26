//! What `master::after_theirs` refuses (D3, RFC 9000 §10.2.2): after the client's CONNECTION_CLOSE a server sends one close and drains. It
//! may send that close again only if it had closed before it came to the client's, for a frame in front of it in the packet that brought it.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::master::*;
use crate::theorem::*;
use quic::codes::*;
use quic::datagram::{SpecOutPacket, SpecPlain};
use quic::frame::SpecFrame;
use quic::payload::PacketKind;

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
#[verifier::spinoff_prover]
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
    hide(broke_first);
    let (l, a) = (ls[k], ls[k].acts.take(n));
    let ps = l.acts[n]->Sent_ps;
    if theirs_last(h, cfg, l) {
        assert(a.take(q) =~= l.acts.take(q) && a[q] == l.acts[q]);
        let b = a.take(q + 1);
        assert(b.drop_last() =~= a.take(q) && b.last() == a[q]);
        let i = frames_in(h, a.take(q)).len() as int;
        assert(frames_in(h, b)[i].f is ConnectionClose);
        lemma_in_start(h, a, q + 1);
        assert(frames_in(h, a)[i] == frames_in(h, b)[i]);
        lemma_has_close(frames_in(h, a), i);
        assert(ours_first(h, cfg, l, a, ps));
        lemma_none_before(h, cfg, l, a, q, ps[m].frames[x]->ConnectionClose_error_code);
        assert(false);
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

} // verus!
