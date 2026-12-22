//! What limits each act of a `Life` (docs/areas, mastercheck): the acts no clause limits.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::MIN_CWND;
#[cfg(verus_keep_ghost)]
use quic::datagram::SpecPlain;

verus! {

/// An act that sends nothing and gives TLS nothing.
pub open spec fn quiet(x: Act) -> bool {
    x is Persist || x is Tick
}

proof fn lemma_quiet_sent(h: Seq<Ev>, a: Seq<Act>, x: Act)
    requires
        quiet(x),
    ensures
        pkts(h, a.push(x)) == pkts(h, a),
        frames_out(h, a.push(x)) == frames_out(h, a),
{
    assert(a.push(x).drop_last() =~= a);
    assert(pkts(h, a.push(x)) =~= pkts(h, a));
    assert(frames_out(h, a.push(x)) =~= frames_out(h, a));
}

proof fn lemma_quiet_tls(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act)
    requires
        quiet(x),
    ensures
        tls(h, cfg, l, a.push(x)) == tls(h, cfg, l, a),
{
    assert(a.push(x).drop_last() =~= a);
}

proof fn lemma_quiet_rtt(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act, to: Addr)
    requires
        quiet(x),
    ensures
        rtt(h, cfg, l, a.push(x), to) == rtt(h, cfg, l, a, to),
{
    assert(a.push(x).drop_last() =~= a);
}

proof fn lemma_still_lost(a: Seq<Act>, x: Act, k: quic::payload::PacketKind, pn: u64)
    requires
        is_lost(a, k, pn),
    ensures
        is_lost(a.push(x), k, pn),
{
    let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Lost { k: k2, pn: n } && k2 == k && n == pn);
    assert(a.push(x)[i] == a[i]);
}

/// MM-13: persistent congestion may be declared again and again on the evidence of the first time: `Persist` has no clause
/// that uses its packets up. Each time the window falls to the minimum whatever was acknowledged since, and each counts as
/// something done for `moves`. RFC 9002 §7.6.2 has the window fall when a period of losses
/// ends in persistent congestion, not again for the same losses.
pub proof fn lemma_persist_again(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr, i: int, j: int)
    requires
        a.len() > 0,
        !(a.last() is Gone),
        persistent_loss(h, cfg, l, a, to, i, j),
    ensures
        act_ok(h, cfg, l, a, Act::Persist { to }),
        cc(h, a.push(Act::Persist { to }), to).cwnd == MIN_CWND,
        persistent_loss(h, cfg, l, a.push(Act::Persist { to }), to, i, j),
{
    let x = Act::Persist { to };
    let b = a.push(x);
    lemma_quiet_sent(h, a, x);
    lemma_quiet_tls(h, cfg, l, a, x);
    lemma_quiet_rtt(h, cfg, l, a, x, to);
    let xs = pkts(h, a);
    assert forall|m: int| i <= m <= j implies is_lost(b, (#[trigger] xs[m]).k, xs[m].pn) by {
        lemma_still_lost(a, x, xs[m].k, xs[m].pn);
    }
    lemma_persist_act(h, cfg, l, a, to, i, j);
    assert(b.drop_last() =~= a);
}

proof fn lemma_persist_act(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr, i: int, j: int)
    requires
        a.len() > 0,
        !(a.last() is Gone),
        persistent_loss(h, cfg, l, a, to, i, j),
    ensures
        act_ok(h, cfg, l, a, Act::Persist { to }),
{
    let x = Act::Persist { to };
    assert(x->Persist_to == to);
    assert(exists|i: int, j: int| #[trigger] persistent_loss(h, cfg, l, a, to, i, j));
}

/// MM-14: a packet may be opened before it came: nothing ties `Opened`'s datagram to the turn the act stands in, so if it
/// may be opened after the clock read `h[c]` it may be opened before it. Its time is then the older one: the round trip its
/// ACK measures is shorter than any that was (RFC 9002 §5.1: latest_rtt = ack_time - send_time_of_largest_acked), and so
/// are the probe timeout, the loss delay and the idle timeout that follow.
pub proof fn lemma_opened_early(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, c: int, at: int, off: nat, gen: nat, seen: nat, p: SpecPlain)
    requires
        a.len() > 0,
        !(a.last() is Gone),
        seen <= a.len(),
        opened_ok(h, cfg, l, a.push(Act::Tick { at: c }), at, off, gen, seen, p),
    ensures
        act_ok(h, cfg, l, a, Act::Opened { at, off, gen, seen, p }),
        time_of(h, a.push(Act::Opened { at, off, gen, seen, p })) == time_of(h, a),
{
    let b = a.push(Act::Tick { at: c });
    let lg = largest_opened(a.take(seen as int), p.kind);
    assert(b.take(seen as int) =~= a.take(seen as int));
    lemma_early_taken(h, cfg, l, a, c, at, off, gen, seen, p);
    lemma_early_same(h, cfg, l, a, c, p.kind, gen);
    lemma_early_keys(h, cfg, l, a, b, ev_data(h[at]), off, p.kind, gen, lg);
    lemma_early_opened(h, cfg, l, a, b, at, off, gen, seen, p);
    lemma_opened_act(h, cfg, l, a, at, off, gen, seen, p);
    lemma_opened_time(h, a, Act::Opened { at, off, gen, seen, p });
}

proof fn lemma_opened_time(h: Seq<Ev>, a: Seq<Act>, x: Act)
    requires
        a.len() > 0,
        x is Opened,
    ensures
        time_of(h, a.push(x)) == time_of(h, a),
{
    assert(a.push(x).drop_last() =~= a);
}

proof fn lemma_early_same(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, c: int, k: quic::payload::PacketKind, g: nat)
    ensures
        keys_of(h, cfg, l, a.push(Act::Tick { at: c }), k, g) == keys_of(h, cfg, l, a, k, g),
{
    lemma_quiet_tls(h, cfg, l, a, Act::Tick { at: c });
}

proof fn lemma_early_opened(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, at: int, off: nat, gen: nat, seen: nat,
    p: SpecPlain)
    requires
        opened_ok(h, cfg, l, b, at, off, gen, seen, p),
        taken_ok(h, cfg, l, a, at, off, gen, seen, p),
        b.take(seen as int) == a.take(seen as int),
        ({
            let lg = largest_opened(a.take(seen as int), p.kind);
            unprotected(h, cfg, l, b, ev_data(h[at]), off, p.kind, gen, lg) == unprotected(h, cfg, l, a, ev_data(h[at]), off, p.kind, gen, lg)
        }),
    ensures
        opened_ok(h, cfg, l, a, at, off, gen, seen, p),
{
}

proof fn lemma_early_keys(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, d: Seq<u8>, off: nat, k: quic::payload::PacketKind,
    g: nat, lg: Option<u64>)
    requires
        keys_of(h, cfg, l, b, k, g) == keys_of(h, cfg, l, a, k, g),
    ensures
        unprotected(h, cfg, l, b, d, off, k, g, lg) == unprotected(h, cfg, l, a, d, off, k, g, lg),
{
    let f = |z: Seq<Act>| Seq::new(3, |i: int| if i == quic::conn::space_idx(k) { keys_of(h, cfg, l, z, k, g) } else { None });
    assert(f(a) =~= f(b));
}

proof fn lemma_early_taken(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, c: int, at: int, off: nat, gen: nat, seen: nat, p: SpecPlain)
    requires
        seen <= a.len(),
        taken_ok(h, cfg, l, a.push(Act::Tick { at: c }), at, off, gen, seen, p),
    ensures
        taken_ok(h, cfg, l, a, at, off, gen, seen, p),
{
    let b = a.push(Act::Tick { at: c });
    assert(b.take(seen as int) =~= a.take(seen as int));
    lemma_quiet_tls(h, cfg, l, a, Act::Tick { at: c });
    lemma_early_ours(h, l, a, c, p.dcid);
    assert forall|i: int| 0 <= i < a.len() implies #[trigger] a[i] == b[i] by {}
}

proof fn lemma_early_ours(h: Seq<Ev>, l: Life, a: Seq<Act>, c: int, cid: Seq<u8>)
    requires
        ours(h, l, a.push(Act::Tick { at: c }), cid),
    ensures
        ours(h, l, a, cid),
{
    let b = a.push(Act::Tick { at: c });
    lemma_quiet_sent(h, a, Act::Tick { at: c });
    if exists|i: int, j: int| #![trigger b[i]->Sent_ps[j]] 0 <= i < b.len() && b[i] is Sent && 0 <= j < b[i]->Sent_ps.len()
        && !(b[i]->Sent_ps[j].kind is OneRtt) && b[i]->Sent_ps[j].scid == cid {
        let (i, j) = choose|i: int, j: int| #![trigger b[i]->Sent_ps[j]] 0 <= i < b.len() && b[i] is Sent && 0 <= j
            < b[i]->Sent_ps.len() && !(b[i]->Sent_ps[j].kind is OneRtt) && b[i]->Sent_ps[j].scid == cid;
        assert(a[i] == b[i]);
        assert(a[i]->Sent_ps[j].scid == cid);
    }
}

proof fn lemma_opened_act(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, off: nat, gen: nat, seen: nat, p: SpecPlain)
    requires
        a.len() > 0,
        !(a.last() is Gone),
        opened_ok(h, cfg, l, a, at, off, gen, seen, p),
    ensures
        act_ok(h, cfg, l, a, Act::Opened { at, off, gen, seen, p }),
{
}

} // verus!
