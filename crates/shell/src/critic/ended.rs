//! How long a connection that a packet ended is kept: `ended_for`, which leaves it to the server which of that packet's
//! frames it took before it stopped.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::{rtt_base, rtt_init};
#[cfg(verus_keep_ghost)]
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::{lemma2_to64, pow2};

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

/// ... and the one that all of them leave, with what the packet did besides (keys it had discarded, say).
pub proof fn lemma_upto_for(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: nat)
    ensures
        kept_upto(h, cfg, l, a, n, false) <= kept_for(h, cfg, l, a, false),
        kept_for(h, cfg, l, a, true) <= kept_upto(h, cfg, l, a, n, true),
    decreases n,
{
    if n > 0 {
        lemma_upto_for(h, cfg, l, a, (n - 1) as nat);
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

proof fn lemma_no_doubling(p: int)
    ensures
        p * pow2(0) == p,
{
    lemma2_to64();
}

proof fn lemma_count_none(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, i: int)
    requires
        0 <= i && news(h, cfg, l, q, o, i),
    ensures
        count_cut(h, cfg, l, q, o, i + 1) == 0,
{
}

/// `kept_cut` where no backoff is left.
proof fn lemma_cut_is(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, b: Seq<Act>, p: int)
    requires
        count_cut(h, cfg, l, a.drop_last(), a.last(), n) == 0 || ends_initial(h, cfg, l, a.drop_last(), a.last()),
        b == a.drop_last().push(cut_to(a.last(), n)),
        p == ptos_to(h, cfg, l, b, current_path(h, cfg, l, a)),
    ensures
        kept_cut(h, cfg, l, a, n, false) <= p,
{
    let y = ptos_to(h, cfg, l, b, current_path(h, cfg, l, a.drop_last()));
    lemma_no_doubling(p);
    lemma_no_doubling(y);
    reveal(kept_cut);
}

/// Once an ACK frame was news, no backoff.
proof fn lemma_cut_news(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int)
    requires
        0 <= i && news(h, cfg, l, a.drop_last(), a.last(), i),
    ensures
        kept_cut(h, cfg, l, a, i + 1, false) <= ptos_to(h, cfg, l, a.drop_last().push(cut_to(a.last(), i + 1)), current_path(h, cfg, l, a)),
{
    lemma_count_none(h, cfg, l, a.drop_last(), a.last(), i);
    let b = a.drop_last().push(cut_to(a.last(), i + 1));
    lemma_cut_is(h, cfg, l, a, i + 1, b, ptos_to(h, cfg, l, b, current_path(h, cfg, l, a)));
}

/// The end that begins with `a`.
#[verifier::spinoff_prover]
proof fn lemma_end_begins(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, long: bool)
    requires
        a.len() > 0 && a.last() is Opened,
        ending(h, cfg, l, a),
        end_at(h, cfg, l, a.drop_last(), long) is None,
    ensures
        end_at(h, cfg, l, a, long) == Some(time_of(h, a) + kept_upto(h, cfg, l, a, a.last()->Opened_p.frames.len(), long)),
{
}

//= https://www.rfc-editor.org/rfc/rfc9002#section-6.2.1
//# The PTO backoff factor is reset when an acknowledgment is received,
//# except in the following case.
/// MM-181 (fixed), which was too strict: the packet that ends a connection may acknowledge first, and its ACK frame ends the backoff before the
/// closing period is reckoned. `gone_ok` still counted the backoff, as `Act::Acked` comes after that packet: a server that kept the connection for
/// three times its PTO was told that it dropped it too soon. It may drop it then.
pub proof fn lemma_end_acks_first_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, i: int, t: int)
    requires
        a.len() > 0 && a.last() is Opened,
        ending(h, cfg, l, a),
        end_at(h, cfg, l, a.drop_last(), false) is None,
        0 <= i < a.last()->Opened_p.frames.len() && news(h, cfg, l, a.drop_last(), a.last(), i),
        t == time_of(h, a) + ptos_to(h, cfg, l, a.drop_last().push(cut_to(a.last(), i + 1)), current_path(h, cfg, l, a)),
    ensures
        end_at(h, cfg, l, a, false) matches Some(d) && d <= t,
{
    lemma_end_begins(h, cfg, l, a, false);
    lemma_upto_bounds(h, cfg, l, a, i + 1, a.last()->Opened_p.frames.len());
    lemma_cut_news(h, cfg, l, a, i);
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-4.9.1
//# Thus, a client MUST discard Initial keys when it first sends a
//# Handshake packet and a server MUST discard Initial keys when it first
//# successfully processes a Handshake packet.
/// MM-186 (fixed), which was too strict: the packet that ends a connection may be the first Handshake packet, and with it the Initial keys go and the
/// backoff ends (RFC 9002 §6.2.2), before any of its frames is read. `gone_ok` still counted the backoff: a server that kept the connection for
/// three times its PTO without it was told that it dropped it too soon. It may drop it then.
pub proof fn lemma_end_ends_initial_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, t: int)
    requires
        a.len() > 0 && a.last() is Opened,
        ending(h, cfg, l, a),
        end_at(h, cfg, l, a.drop_last(), false) is None,
        ends_initial(h, cfg, l, a.drop_last(), a.last()),
        t == time_of(h, a) + ptos_to(h, cfg, l, a.drop_last().push(cut_to(a.last(), 0)), current_path(h, cfg, l, a)),
    ensures
        end_at(h, cfg, l, a, false) matches Some(d) && d <= t,
{
    let b = a.drop_last().push(cut_to(a.last(), 0));
    lemma_end_begins(h, cfg, l, a, false);
    lemma_upto_bounds(h, cfg, l, a, 0, a.last()->Opened_p.frames.len());
    lemma_cut_is(h, cfg, l, a, 0, b, ptos_to(h, cfg, l, b, current_path(h, cfg, l, a)));
}

/// MM-182 (fixed), which was too strict: a server stops at the frame that ends the connection, and an ACK frame behind that one gives its round trip no
/// sample and ends no backoff. It may sleep for the period as the frames before left it.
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

/// A packet without an ACK frame, before any PTO expired and any round trip was measured: the period is the first one, whichever frames were taken.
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
        count_cut(h, cfg, l, Seq::empty(), o, m) == 0,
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
    assert(pto_count(h, cfg, l, q) == 0);
    assert forall|i: int| 0 <= i < m implies !#[trigger] news(h, cfg, l, q, o, i) by {
        lemma_no_news(h, cfg, l, q, o, i);
    }
}

proof fn lemma_no_news(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: Seq<Act>, o: Act, i: int)
    requires
        0 <= i < o->Opened_p.frames.len(),
        !(o->Opened_p.frames[i] is Ack),
    ensures
        !news(h, cfg, l, q, o, i),
{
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
    let x = 3 * rtt_base(rtt_init(), their_mad(Seq::empty()), PacketKind::OneRtt);
    assert(a.last() == a[0] && q.push(c).len() == 1);
    assert(count_cut(h, cfg, l, q, o, m) == 0);
    lemma_no_doubling(x);
    reveal(kept_cut);
}

} // verus!
