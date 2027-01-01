//! How long a connection that a packet ended is kept: `ended_for`, which leaves it to the server which of that packet's
//! frames it took before it stopped.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::closing_period::{lemma_brought, lemma_closed_whole, lemma_one_bringer};
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::{rtt_base, rtt_init};
#[cfg(verus_keep_ghost)]
use quic::codes::AEAD_LIMIT_REACHED;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p10a::hs_deadline;
#[cfg(verus_keep_ghost)]
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;

verus! {

/// `ended_for` allows every period that some number of the packet's frames leaves.
pub proof fn lemma_upto_bounds(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, m: int, n: nat)
    requires
        0 <= m <= n,
    ensures
        kept_upto(h, cfg, l, a, n, false) <= kept_cut(h, cfg, l, a, m, false),
        kept_cut(h, cfg, l, a, m, true) <= kept_upto(h, cfg, l, a, n, true),
    decreases n,
{
    if m < n {
        lemma_upto_bounds(h, cfg, l, a, m, (n - 1) as nat);
    }
}

/// ... and no other: it is one of them, or `kept_for`.
pub proof fn lemma_upto_one(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: nat, long: bool)
    ensures
        kept_upto(h, cfg, l, a, n, long) == kept_for(h, cfg, l, a, long) || exists|m: int| 0 <= m <= n && kept_upto(h, cfg, l, a, n, long)
            == #[trigger] kept_cut(h, cfg, l, a, m, long),
    decreases n,
{
    if n > 0 {
        lemma_upto_one(h, cfg, l, a, (n - 1) as nat, long);
    }
}

/// The least period is no longer than the one that the first `n` frames give the path the packet left the connection on.
proof fn lemma_cut_is(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int)
    ensures
        kept_cut(h, cfg, l, a, n, false) <= ptos_to(h, cfg, l, a.drop_last().push(cut_to(a.last(), n)), current_path(h, cfg, l, a)),
{
    reveal(kept_cut);
}

/// The end that begins with `a`.
proof fn lemma_end_begins(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, long: bool)
    requires
        a.len() > 0 && a.last() is Opened,
        ending(h, cfg, l, a),
        end_at(h, cfg, l, a.drop_last(), long) is None,
    ensures
        end_at(h, cfg, l, a, long) == Some(time_of(h, a) + kept_upto(h, cfg, l, a, a.last()->Opened_p.frames.len(), long)),
{
}

/// MM-181 (fixed), which was too strict: the packet that ends a connection may acknowledge first, and its ACK frame gives the round trip a sample
/// before the closing period is reckoned. A server that kept the connection for three times its PTO as some first frames of the packet left it may drop it then.
pub proof fn lemma_end_acks_first_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, t: int)
    requires
        a.len() > 0 && a.last() is Opened,
        ending(h, cfg, l, a),
        end_at(h, cfg, l, a.drop_last(), false) is None,
        0 <= n <= a.last()->Opened_p.frames.len(),
        t == time_of(h, a) + ptos_to(h, cfg, l, a.drop_last().push(cut_to(a.last(), n)), current_path(h, cfg, l, a)),
    ensures
        end_at(h, cfg, l, a, false) matches Some(d) && d <= t,
{
    lemma_end_begins(h, cfg, l, a, false);
    lemma_upto_bounds(h, cfg, l, a, n, a.last()->Opened_p.frames.len());
    lemma_cut_is(h, cfg, l, a, n);
}

/// MM-182 (fixed), which was too strict: a server stops at the frame that ends the connection, and an ACK frame behind that one gives its round trip no
/// sample. It may sleep for the period as the frames before left it.
pub proof fn lemma_end_acks_late_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int)
    requires
        a.len() > 0 && a.last() is Opened,
        ending(h, cfg, l, a),
        end_at(h, cfg, l, a.drop_last(), true) is None,
        0 <= n <= a.last()->Opened_p.frames.len(),
    ensures
        end_at(h, cfg, l, a, true) matches Some(d) && time_of(h, a) + kept_cut(h, cfg, l, a, n, true) <= d,
{
    lemma_end_begins(h, cfg, l, a, true);
    lemma_upto_bounds(h, cfg, l, a, n, a.last()->Opened_p.frames.len());
}

/// The period that such a close begins.
proof fn lemma_close_period(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: int)
    requires
        a.len() > 0 && a.last() is Sent,
        brought_close(h, cfg, l, a, s),
    ensures
        ended_for(h, cfg, l, a, false) <= kept_upto(h, cfg, l, a.take(s + 1), a[s]->Opened_p.frames.len(), false),
{
    reveal(ended_closed);
    let c = choose|c: int| #[trigger] brought_close(h, cfg, l, a, c);
    lemma_one_bringer(h, cfg, l, a, c, s);
}

/// The end that begins with `a`, whatever ended it.
proof fn lemma_end_first(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, e: int)
    requires
        a.len() > 0,
        ending(h, cfg, l, a),
        end_at(h, cfg, l, a.drop_last(), false) is None,
        e == ended_for(h, cfg, l, a, false),
    ensures
        end_at(h, cfg, l, a, false) == Some(time_of(h, a) + e),
{
}

/// Named after the old rule, which counted such a close from the PTO as the whole packet left it. The packet brings a reason that the server may
/// close for, and an ACK frame of it raises the round trip. A server that refused the frame before that one never took the ACK: three times the PTO
/// as the first `n` frames left it, from the close on, is long enough (RFC 9000 §10.2).
pub proof fn lemma_close_before_ack_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: int, n: int)
    requires
        a.len() > 0 && a.last() is Sent,
        ending(h, cfg, l, a),
        end_at(h, cfg, l, a.drop_last(), false) is None,
        brought_close(h, cfg, l, a, s),
        0 <= n <= a[s]->Opened_p.frames.len(),
    ensures
        end_at(h, cfg, l, a, false) matches Some(d) && d <= time_of(h, a) + ptos_to(h, cfg, l, a.take(s).push(cut_to(a[s], n)), current_path(h, cfg,
            l, a.take(s + 1))),
{
    lemma_brought(h, cfg, l, a, s);
    lemma_close_period(h, cfg, l, a, s);
    lemma_end_first(h, cfg, l, a, ended_for(h, cfg, l, a, false));
    lemma_packet_cut(h, cfg, l, a, s, n);
}

/// The least over the cuts of the packet of act `s` is no more than the period as its first `n` frames left it.
proof fn lemma_packet_cut(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: int, n: int)
    requires
        0 <= s < a.len(),
        a[s] is Opened,
        0 <= n <= a[s]->Opened_p.frames.len(),
    ensures
        kept_upto(h, cfg, l, a.take(s + 1), a[s]->Opened_p.frames.len(), false) <= ptos_to(h, cfg, l, a.take(s).push(cut_to(a[s], n)), current_path(
            h, cfg, l, a.take(s + 1))),
{
    let b = a.take(s + 1);
    assert(b.drop_last() =~= a.take(s) && b.last() == a[s]);
    lemma_upto_bounds(h, cfg, l, b, n, a[s]->Opened_p.frames.len());
    lemma_cut_is(h, cfg, l, b, n);
}

/// The near case: the reason stood before the last packet was opened, so the server went on reading after it. The whole of what it took counts, and
/// a state gone sooner is refused.
pub proof fn lemma_reason_before_last_packet_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: int)
    requires
        a.len() > 0 && a.last() is Sent,
        ending(h, cfg, l, a),
        end_at(h, cfg, l, a.drop_last(), false) is None,
        0 <= s < a.len() && a[s] is Opened,
        forall|i: int| s < i < a.len() ==> !((#[trigger] a[i]) is Opened),
        closed_by_us(h, a) matches Some((app, c)) && may_close_read(h, cfg, l, a.take(s), app, c),
    ensures
        end_at(h, cfg, l, a, false) == Some(time_of(h, a) + kept_for(h, cfg, l, a, false)),
{
    assert forall|t: int| !#[trigger] brought_close(h, cfg, l, a, t) by {
        if brought_close(h, cfg, l, a, t) {
            lemma_brought(h, cfg, l, a, t);
            if t < s {
                assert(a[s] is Opened);
            } else if s < t {
                assert(a[t] is Opened);
            }
        }
    }
    lemma_end_whole(h, cfg, l, a);
}

/// ... and so of a reason that the server MUST close for, which ends the connection with its packet (`ending`), and of the other closes of ours that
/// no frame refused brought: the application's, and the AEAD's limits', which close once the packets are through.
pub proof fn lemma_other_close_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        a.len() > 0 && a.last() is Sent,
        ending(h, cfg, l, a),
        end_at(h, cfg, l, a.drop_last(), false) is None,
        must_close(h, cfg, l, a) || (closed_by_us(h, a) matches Some((app, c)) && (app || c == AEAD_LIMIT_REACHED)),
    ensures
        end_at(h, cfg, l, a, false) == Some(time_of(h, a) + kept_for(h, cfg, l, a, false)),
{
    assert forall|t: int| !#[trigger] brought_close(h, cfg, l, a, t) by {
        if brought_close(h, cfg, l, a, t) {
            lemma_brought(h, cfg, l, a, t);
        }
    }
    lemma_end_whole(h, cfg, l, a);
}

/// An end that begins with a datagram of ours that no packet's refused frame brought.
proof fn lemma_end_whole(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        a.len() > 0 && a.last() is Sent,
        ending(h, cfg, l, a),
        end_at(h, cfg, l, a.drop_last(), false) is None,
        forall|t: int| !#[trigger] brought_close(h, cfg, l, a, t),
    ensures
        end_at(h, cfg, l, a, false) == Some(time_of(h, a) + kept_for(h, cfg, l, a, false)),
{
    lemma_closed_whole(h, cfg, l, a, false);
    lemma_end_first(h, cfg, l, a, kept_for(h, cfg, l, a, false));
}

/// A packet without an ACK frame, before any round trip was measured: the period is the first one, whichever frames were taken.
pub proof fn lemma_ended_first(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, long: bool, e: int)
    requires
        a.len() == 1 && a[0] is Opened,
        forall|i: int| 0 <= i < a[0]->Opened_p.frames.len() ==> !((#[trigger] a[0]->Opened_p.frames[i]) is Ack),
        e == 3 * rtt_base(rtt_init(), their_mad(Seq::empty()), PacketKind::OneRtt),
        kept_for(h, cfg, l, a, long) == e,
    ensures
        ended_for(h, cfg, l, a, long) == e,
{
    let fs = a[0]->Opened_p.frames;
    assert forall|m: int| 0 <= m <= fs.len() implies #[trigger] kept_cut(h, cfg, l, a, m, long) == e by {
        lemma_cut_first(h, cfg, l, a, m, long);
    }
    lemma_upto_one(h, cfg, l, a, fs.len(), long);
}

/// A life's first packet, cut, measured nothing if no frame of it is an ACK.
proof fn lemma_cut_unmeasured(h: Seq<Ev>, cfg: SpecConfig, l: Life, o: Act, m: int, to: Addr)
    requires
        o is Opened,
        0 <= m <= o->Opened_p.frames.len(),
        forall|i: int| 0 <= i < o->Opened_p.frames.len() ==> !((#[trigger] o->Opened_p.frames[i]) is Ack),
    ensures
        rtt(h, cfg, l, seq![cut_to(o, m)], to) == rtt_init(),
        tls(h, cfg, l, seq![cut_to(o, m)]).1.len() == 0,
{
    let (q, c) = (Seq::<Act>::empty(), cut_to(o, m));
    let b = seq![c];
    let cs = c->Opened_p.frames;
    assert(b.drop_last() =~= q && b.last() == c);
    assert(rtt(h, cfg, l, b, to) == rtt_acked(h, cfg, l, q, c, cs.len() as int, to));
    assert forall|i: int| 0 <= i < cs.len() implies !((#[trigger] cs[i]) is Ack) by {
        assert(cs[i] == o->Opened_p.frames[i]);
    }
    assert(rtt(h, cfg, l, q, to) == rtt_init());
    crate::critic::rtt::lemma_no_sample(h, cfg, l, q, c, cs.len(), to);
    lemma_tls_first(h, cfg, l, c);
}

proof fn lemma_tls_first(h: Seq<Ev>, cfg: SpecConfig, l: Life, c: Act)
    requires
        c is Opened,
    ensures
        tls(h, cfg, l, seq![c]).1.len() == 0,
{
    let b = seq![c];
    assert(b.last() == c && b.drop_last().len() == 0);
    assert(tls(h, cfg, l, b.drop_last()).1.len() == 0);
}

proof fn lemma_longest_one(h: Seq<Ev>, cfg: SpecConfig, l: Life, c: Act)
    requires
        c is Opened,
        ptos_to(h, cfg, l, seq![c], ev_peer(h[c->Opened_at])) >= 0,
    ensures
        longest_ptos(h, cfg, l, seq![c], 1) == ptos_to(h, cfg, l, seq![c], ev_peer(h[c->Opened_at])),
{
    reveal_with_fuel(longest_ptos, 2);
    assert(seq![c][0] == c);
}

proof fn lemma_cut_first(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, m: int, long: bool)
    requires
        a.len() == 1 && a[0] is Opened,
        0 <= m <= a[0]->Opened_p.frames.len(),
        forall|i: int| 0 <= i < a[0]->Opened_p.frames.len() ==> !((#[trigger] a[0]->Opened_p.frames[i]) is Ack),
    ensures
        kept_cut(h, cfg, l, a, m, long) == 3 * rtt_base(rtt_init(), their_mad(Seq::empty()), PacketKind::OneRtt),
{
    let (q, o) = (a.drop_last(), a.last());
    let c = cut_to(o, m);
    assert(q =~= Seq::empty() && q.push(c) =~= seq![c]);
    lemma_cut_unmeasured(h, cfg, l, o, m, current_path(h, cfg, l, a));
    lemma_cut_unmeasured(h, cfg, l, o, m, ev_peer(h[c->Opened_at]));
    assert(tls(h, cfg, l, seq![c]).1 =~= Seq::empty());
    lemma_longest_one(h, cfg, l, c);
    assert(a.last() == a[0] && q.push(c).len() == 1);
    reveal(kept_cut);
}

/// An end that no act brought leaves no datagram whose later packets could have shortened its period.
pub proof fn lemma_no_end_no_period(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        end_at(h, cfg, l, a, false) is None,
    ensures
        !datagram_period_over(h, cfg, l, a),
{
    reveal(datagram_period_over);
    assert forall|s: int, m: int| !#[trigger] ended_in_datagram(h, cfg, l, a, s, m) by {
        if ended_in_datagram(h, cfg, l, a, s, m) {
            let n = choose|n: int| s < n < m && #[trigger] ending(h, cfg, l, a.take(n));
            lemma_ending_has_end(h, cfg, l, a, n);
        }
    }
}

proof fn lemma_ending_has_end(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int)
    requires
        0 < n <= a.len(),
        ending(h, cfg, l, a.take(n)),
    ensures
        end_at(h, cfg, l, a, false) is Some,
    decreases a.len(),
{
    if n == a.len() {
        assert(a.take(n) =~= a);
    } else {
        assert(a.drop_last().take(n) =~= a.take(n));
        lemma_ending_has_end(h, cfg, l, a.drop_last(), n);
    }
}

/// Named after the old rule, which measured the end at the first packet that brought it. A datagram's first packet ends the connection and an ACK
/// frame in its second shortens the PTO: the server, which closes once the datagram is through, may drop the state three of the shorter PTOs later
/// (crates/quictls/tests/server_g.rs, `an_ack_behind_a_superseded_byte_shortens_the_period`).
pub proof fn lemma_end_before_the_datagrams_ack_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: int, m: int)
    requires
        ended_in_datagram(h, cfg, l, a, s, m),
        time_of(h, a.take(m)) + kept_for(h, cfg, l, a.take(m), false) <= time_of(h, a),
    ensures
        gone_ok(h, cfg, l, a),
{
    reveal(datagram_period_over);
}

/// The near case: the end did not begin within a datagram before that datagram's last packet, as when the packets behind it came in later
/// datagrams. Then the end measured where it began still stands, and a state gone sooner, not idle and with no other ground, is refused.
pub proof fn lemma_end_in_no_datagram_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, t: int)
    requires
        end_at(h, cfg, l, a, false) == Some(t) && time_of(h, a) < t,
        forall|s: int, n: int|
            0 <= s < n < a.len() && a[s] is Opened && #[trigger] ending(h, cfg, l, a.take(n)) && !(#[trigger] ending(h, cfg, l, a.take(s)))
                ==> forall|i: int| n <= i < a.len() && (#[trigger] a[i]) is Opened ==> dgram_of(a[i]) != dgram_of(a[s]),
        !(idle_at(h, cfg, l, a, false) matches Some(d) && d <= time_of(h, a)),
        !spent(h, cfg, l, a) && !no_path(h, cfg, l, a),
        hs_complete(h, cfg, l, a) || time_of(h, a) < hs_deadline(time_of(h, a.take(1))),
        forall|n: int| !#[trigger] shut_unsaid(h, cfg, l, a, n),
    ensures
        !gone_ok(h, cfg, l, a),
{
    reveal(datagram_period_over);
    assert(!datagram_period_over(h, cfg, l, a)) by {
        assert forall|s: int, m: int| !#[trigger] ended_in_datagram(h, cfg, l, a, s, m) by {
            if ended_in_datagram(h, cfg, l, a, s, m) {
                let n = choose|n: int| s < n < m && #[trigger] ending(h, cfg, l, a.take(n));
                assert(a[m - 1] is Opened);
            }
        }
    }
}

} // verus!
