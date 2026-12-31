//! A good run to its end (docs/areas, mastercheck): `alert`'s answer to Appendix A.2's packet, then the closing period of
//! three probe timeouts (RFC 9000 §10.2) slept through, and the connection's state dropped.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::alert::*;
#[cfg(verus_keep_ghost)]
use super::hello::*;
#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::api::recovery::{rtt_base, rtt_init};
#[cfg(verus_keep_ghost)]
use quic::datagram::SpecPlain;
#[cfg(verus_keep_ghost)]
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quic::protect::rfc_protect_g;
#[cfg(verus_keep_ghost)]
use quictls::keys::rfc_initial_keys;
#[cfg(verus_keep_ghost)]
use quic::tp::server_tp_wf;
#[cfg(verus_keep_ghost)]
use tls::flight::Level;

verus! {

/// The closing period before any round trip was measured: three times 333 ms, four times half that, and the default
/// max_ack_delay of 25 ms (RFC 9002 §6.2.1, §6.2.2).
pub open spec fn first_closing() -> int {
    3_072_000int
}

/// The last clock read, once the closing period is over: at `later`, after a sleep to its end.
pub open spec fn woken(read: u64, later: u64) -> Ev {
    Ev::Clock { read: later, now: later, slept: Some(Some((read + first_closing()) as u64)) }
}

pub open spec fn c_run(cfg: SpecConfig, read: u64, later: u64, pool: Seq<u8>, from: Addr, p: SpecPlain, d: Seq<u8>) -> Seq<Ev> {
    b_run(cfg, read, pool, from, p, d).push(woken(read, later))
}

pub open spec fn c_life(cfg: SpecConfig, p: SpecPlain, ch: Seq<u8>, pool: Seq<u8>) -> Life {
    Life { acts: b_acts(p, ch, pool).push(Act::Tick { at: 5 }).push(Act::Gone { at: 6 }), ..b_life(cfg, p, ch, pool) }
}

/// The clocks of the run: the closing period is over when it wakes.
pub open spec fn long_enough(read: u64, later: u64) -> bool {
    read + first_closing() <= later < crate::io::CLOCK_END
}

proof fn lemma_first_period()
    ensures
        3 * rtt_base(rtt_init(), 25_000, PacketKind::OneRtt) == first_closing(),
{
}

/// No acknowledgment came, so nothing was measured.
proof fn lemma_unmeasured(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr, p: SpecPlain, ch: Seq<u8>)
    requires
        1 <= a.len() <= 2,
        a[0] == (Act::Opened { at: 3, off: 0, gen: 0, seen: 0, p }),
        a.len() == 2 ==> a[1] is Tls,
        p.frames == seq![SpecFrame::Crypto { offset: 0, data: ch }],
    ensures
        rtt(h, cfg, l, a, to) == rtt_init(),
{
    let b = if a.len() == 2 { a.drop_last() } else { a };
    assert(b.len() == 1 && b.last() == a[0]);
    assert(rtt(h, cfg, l, b.drop_last(), to) == rtt_init());
    crate::critic::rtt::lemma_no_sample(h, cfg, l, b.drop_last(), a[0], p.frames.len(), to);
    assert(rtt(h, cfg, l, b, to) == rtt_init());
}

/// Three PTOs to any address, as the packet left them.
proof fn lemma_ptos_first(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, to: Addr, p: SpecPlain, ch: Seq<u8>)
    requires
        1 <= a.len() <= 2,
        a[0] == (Act::Opened { at: 3, off: 0, gen: 0, seen: 0, p }),
        a.len() == 2 ==> a[1] is Tls,
        p.frames == seq![SpecFrame::Crypto { offset: 0, data: ch }],
        tls(h, cfg, l, a).1.len() == 0,
    ensures
        ptos_to(h, cfg, l, a, to) == first_closing(),
{
    lemma_unmeasured(h, cfg, l, a, to, p, ch);
    lemma_first_period();
    lemma_first_delay();
    assert(tls(h, cfg, l, a).1 =~= Seq::empty());
}

/// The longest of them is that.
proof fn lemma_longest_is(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, p: SpecPlain, ch: Seq<u8>)
    requires
        1 <= a.len() <= 2,
        a[0] == (Act::Opened { at: 3, off: 0, gen: 0, seen: 0, p }),
        a.len() == 2 ==> a[1] is Tls,
        p.frames == seq![SpecFrame::Crypto { offset: 0, data: ch }],
        tls(h, cfg, l, a).1.len() == 0,
    ensures
        longest_ptos(h, cfg, l, a, a.len()) == first_closing(),
{
    let to = ev_peer(h[a[0]->Opened_at]);
    lemma_ptos_first(h, cfg, l, a, to, p, ch);
    lemma_longest_first(h, cfg, l, a);
}

/// Those of the address the connection is at are.
proof fn lemma_three_is(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, p: SpecPlain, ch: Seq<u8>)
    requires
        1 <= a.len() <= 2,
        a[0] == (Act::Opened { at: 3, off: 0, gen: 0, seen: 0, p }),
        a.len() == 2 ==> a[1] is Tls,
        p.frames == seq![SpecFrame::Crypto { offset: 0, data: ch }],
        tls(h, cfg, l, a).1.len() == 0,
    ensures
        three_ptos(h, cfg, l, a) == first_closing(),
{
    lemma_ptos_first(h, cfg, l, a, current_path(h, cfg, l, a), p, ch);
}

/// Three PTOs, as the packet left them.
#[verifier::spinoff_prover]
proof fn lemma_kept(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, p: SpecPlain, ch: Seq<u8>, long: bool)
    requires
        1 <= a.len() <= 2,
        a[0] == (Act::Opened { at: 3, off: 0, gen: 0, seen: 0, p }),
        a.len() == 2 ==> a[1] is Tls,
        p.frames == seq![SpecFrame::Crypto { offset: 0, data: ch }],
        tls(h, cfg, l, a).1.len() == 0,
    ensures
        kept_for(h, cfg, l, a, long) == first_closing(),
{
    hide(tls);
    hide(longest_ptos);
    hide(three_ptos);
    lemma_three_is(h, cfg, l, a, p, ch);
    lemma_longest_is(h, cfg, l, a, p, ch);
}

/// The one address is the first packet's.
proof fn lemma_longest_first(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        1 <= a.len() <= 2,
        a[0] is Opened,
        a.len() == 2 ==> a[1] is Tls,
        ptos_to(h, cfg, l, a, ev_peer(h[a[0]->Opened_at])) >= 0,
    ensures
        longest_ptos(h, cfg, l, a, a.len()) == ptos_to(h, cfg, l, a, ev_peer(h[a[0]->Opened_at])),
{
    assert(longest_ptos(h, cfg, l, a, 0) == 0);
    assert(longest_ptos(h, cfg, l, a, 1) == ptos_to(h, cfg, l, a, ev_peer(h[a[0]->Opened_at])));
}

/// The closing period runs from the first act: every act of the turn has its time.
proof fn lemma_period(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, p: SpecPlain, ch: Seq<u8>, read: u64, long: bool)
    requires
        1 <= a.len() <= 2,
        a[0] == (Act::Opened { at: 3, off: 0, gen: 0, seen: 0, p }),
        a.len() == 2 ==> a[1] is Tls,
        h.len() > 3 && ev_now(h[3]) == read,
        p.frames == seq![SpecFrame::Crypto { offset: 0, data: ch }],
        tls(h, cfg, l, a).1.len() == 0,
    ensures
        time_of(h, a) + ended_for(h, cfg, l, a, long) == read + first_closing(),
{
    lemma_kept(h, cfg, l, a, p, ch, long);
    lemma_first_time(h, a);
    if a.len() == 2 {
        lemma_no_close(h, cfg, l, a);
        crate::closing_period::lemma_closed_whole(h, cfg, l, a, long);
    }
    if a.len() == 1 {
        lemma_first_period();
        lemma_first_delay();
        crate::critic::ended::lemma_ended_first(h, cfg, l, a, long, first_closing());
    }
}

/// A packet and what TLS made of it are no close of ours.
proof fn lemma_no_close(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        a.len() == 2 && a[0] is Opened && a[1] is Tls,
    ensures
        forall|s: int| !#[trigger] brought_close(h, cfg, l, a, s),
{
    reveal_with_fuel(closed_by_us, 3);
    assert(a.drop_last().last() == a[0] && a.drop_last().drop_last().len() == 0);
    assert(closed_by_us(h, a) is None);
    assert forall|s: int| !#[trigger] brought_close(h, cfg, l, a, s) by {
        reveal(brought_close);
    }
}

proof fn lemma_first_delay()
    ensures
        their_mad(Seq::empty()) == 25_000,
{
    assert(peer_params(Seq::empty()) is None);
}

proof fn lemma_first_time(h: Seq<Ev>, a: Seq<Act>)
    requires
        1 <= a.len() <= 2 && a[0] is Opened,
        a.len() == 2 ==> a[1] is Tls,
    ensures
        time_of(h, a) == ev_now(h[a[0]->Opened_at]),
{
    if a.len() == 2 {
        assert(a.drop_last().last() == a[0]);
        assert(time_of(h, a.drop_last()) == ev_now(h[a[0]->Opened_at]));
    }
}

/// The connection's end is that period after the packet that broke it, from the act that shows it broken on.
proof fn lemma_end(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, p: SpecPlain, ch: Seq<u8>, read: u64, long: bool)
    requires
        a.len() == 2,
        a[0] == (Act::Opened { at: 3, off: 0, gen: 0, seen: 0, p }),
        a[1] == (Act::Tls { level: Level::Initial, data: ch, rand: 2 }),
        h.len() > 3 && ev_now(h[3]) == read,
        ch.len() == 241 && ch[0] != tls::codes::HT_CLIENT_HELLO,
        p.frames == seq![SpecFrame::Crypto { offset: 0, data: ch }],
    ensures
        end_at(h, cfg, l, a, long) == Some(read + first_closing()),
{
    lemma_alert_stops(h, cfg, l, a, ch);
    lemma_alert_owed(h, cfg, l, a);
    lemma_is_ending(h, cfg, l, a);
    let b = a.drop_last();
    lemma_no_tls(h, cfg, l, b);
    lemma_no_end(h, cfg, l, b.drop_last(), long);
    lemma_period(h, cfg, l, a, p, ch, read, long);
    lemma_period(h, cfg, l, b, p, ch, read, long);
    lemma_end_step(h, cfg, l, b, read + first_closing(), long);
    lemma_end_step(h, cfg, l, a, read + first_closing(), long);
}

proof fn lemma_no_tls(h: Seq<Ev>, cfg: SpecConfig, l: Life, b: Seq<Act>)
    requires
        b.len() == 1,
        b[0] is Opened,
    ensures
        tls(h, cfg, l, b).1.len() == 0,
{
    assert(b.last() == b[0]);
    assert(tls(h, cfg, l, b.drop_last()).1.len() == 0);
}

proof fn lemma_no_end(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, long: bool)
    requires
        a.len() == 0,
    ensures
        end_at(h, cfg, l, a, long) is None,
{
}

/// The end begins with `a`, or began before it with the same time.
proof fn lemma_end_step(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, e: int, long: bool)
    requires
        a.len() > 0,
        end_at(h, cfg, l, a.drop_last(), long) matches Some(t) ==> t == e,
        time_of(h, a) + ended_for(h, cfg, l, a, long) == e,
    ensures
        end_at(h, cfg, l, a, long) matches Some(t) ==> t == e,
        ending(h, cfg, l, a) ==> end_at(h, cfg, l, a, long) == Some(e),
{
}

/// An end once reached stays.
proof fn lemma_end_stays(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act, long: bool)
    requires
        end_at(h, cfg, l, a, long) is Some,
    ensures
        end_at(h, cfg, l, a.push(x), long) == end_at(h, cfg, l, a, long),
{
    assert(a.push(x).drop_last() =~= a);
}

// ---------------------------------------------------------------------------------------------------------------------
// The sleep, and the state dropped
// ---------------------------------------------------------------------------------------------------------------------

/// The run, its life, and what they are made of.
pub open spec fn parted(h: Seq<Ev>, cfg: SpecConfig, l: Life, p: SpecPlain, ch: Seq<u8>, read: u64, later: u64, pool: Seq<u8>, from: Addr, d: Seq<u8>,
    w: Seq<u8>) -> bool {
    &&& alert_first(h, cfg, l, p, ch, read, pool, from, d, w)
    &&& h.len() == 6 && h[5] == woken(read, later)
    &&& l.acts.len() == 5 && l.acts[3] == (Act::Tick { at: 5 }) && l.acts[4] == (Act::Gone { at: 6 })
    &&& long_enough(read, later)
}

/// The three acts of the turn that closed it.
proof fn lemma_closed(h: Seq<Ev>, cfg: SpecConfig, l: Life, p: SpecPlain, ch: Seq<u8>, read: u64, pool: Seq<u8>, from: Addr, d: Seq<u8>, w: Seq<u8>, long: bool)
    requires
        alert_first(h, cfg, l, p, ch, read, pool, from, d, w),
    ensures
        end_at(h, cfg, l, l.acts.take(3), long) == Some(read + first_closing()),
        closed_by_us(h, l.acts.take(3)) is Some,
{
    let b = l.acts.take(2);
    assert(l.acts.take(3) =~= b.push(l.acts[2]));
    lemma_end(h, cfg, l, b, p, ch, read, long);
    lemma_end_stays(h, cfg, l, b, l.acts[2], long);
    lemma_close_seen(h, b, b_close(pool, p.scid), 4, Seq::empty().push(0));
}

proof fn lemma_close_seen(h: Seq<Ev>, b: Seq<Act>, q: quic::datagram::SpecOutPacket, at: int, gens: Seq<nat>)
    requires
        q.frames.len() == 1 && q.frames[0] is ConnectionClose,
    ensures
        closed_by_us(h, b.push(Act::Sent { at, ps: Seq::empty().push(q), gens })) is Some,
{
    let ps = Seq::empty().push(q);
    let a = b.push(Act::Sent { at, ps, gens });
    assert(a.drop_last() =~= b);
    let fs = frames_of(0, arbitrary(), ps);
    assert(ps.last() == q);
    assert(frames_of(0, arbitrary(), ps.drop_last()).len() == 0);
    assert(fs.len() == 1 && fs.last().f is ConnectionClose);
}

/// It may sleep until the closing period is over, and no longer.
proof fn lemma_sleeps(h: Seq<Ev>, cfg: SpecConfig, l: Life, p: SpecPlain, ch: Seq<u8>, read: u64, later: u64, pool: Seq<u8>, from: Addr,
    d: Seq<u8>, w: Seq<u8>)
    requires
        parted(h, cfg, l, p, ch, read, later, pool, from, d, w),
    ensures
        asleep_fine(h.take(5), cfg, l, l.acts.take(3), Some((read + first_closing()) as u64)),
{
    let g = h.take(5);
    let a = l.acts.take(3);
    assert(alert_first(g, cfg, l, p, ch, read, pool, from, d, w));
    lemma_closed(g, cfg, l, p, ch, read, pool, from, d, w, true);
    assert(ending(g, cfg, l, a));
    lemma_closed_where(g, cfg, l, a, p, ch, pool);
    assert(asleep_fine(g, cfg, l, a, Some((read + first_closing()) as u64))) by {
        reveal(asleep_fine);
        reveal(crate::critic::debt::owing);
        assert forall|x: Duty| !#[trigger] owes(g, cfg, l, a, Some((read + first_closing()) as u64), x) by {
            crate::critic::debt::lemma_ending_owes(g, cfg, l, a, read + first_closing(), x);
        }
    }
}

/// A datagram sent hands TLS nothing.
proof fn lemma_sent_tls(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        a.len() > 0,
        a.last() is Sent,
    ensures
        tls(h, cfg, l, a) == tls(h, cfg, l, a.drop_last()),
{
}

proof fn lemma_close_in_first(a: Seq<Act>, i: int)
    requires
        0 <= i < a.len() && a[i] is Sent,
        a[i]->Sent_ps.len() > 0 && a[i]->Sent_ps[0].frames.len() > 0 && a[i]->Sent_ps[0].frames[0] is ConnectionClose,
    ensures
        close_in(a, a[i]->Sent_ps[0].kind),
{
}

/// The close went out in the one space whose keys there are.
proof fn lemma_closed_where(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, p: SpecPlain, ch: Seq<u8>, pool: Seq<u8>)
    requires
        a.len() == 3,
        a[0] is Opened,
        a[1] == (Act::Tls { level: Level::Initial, data: ch, rand: 2 }),
        a[2] matches Act::Sent { ps, .. } && ps.len() == 1 && ps[0] == b_close(pool, p.scid),
        ch.len() == 241 && ch[0] != tls::codes::HT_CLIENT_HELLO,
        pool.len() == crate::io::RAND_POOL && p.scid.len() == 0,
    ensures
        close_in(a, PacketKind::Initial),
        tls(h, cfg, l, a).1.len() == 0,
{
    let b = a.drop_last();
    assert(b[0] == a[0] && b[1] == a[1]);
    lemma_alert_stops(h, cfg, l, b, ch);
    lemma_sent_tls(h, cfg, l, a);
    lemma_close_shape(pool, p.scid);
    lemma_close_in_first(a, 2);
}

/// The time of the last reading of the clock.
#[verifier::spinoff_prover]
proof fn lemma_period_time(h: Seq<Ev>, a: Seq<Act>, read: u64, later: u64)
    requires
        h.len() == 6 && h[5] == woken(read, later),
        a.len() == 4 && a[3] == (Act::Tick { at: 5 }),
    ensures
        time_of(h, a) == later,
{
}

/// The closing period is over at the last clock read.
#[verifier::spinoff_prover]
proof fn lemma_period_over(h: Seq<Ev>, cfg: SpecConfig, l: Life, p: SpecPlain, ch: Seq<u8>, read: u64, later: u64, pool: Seq<u8>, from: Addr,
    d: Seq<u8>, w: Seq<u8>)
    requires
        parted(h, cfg, l, p, ch, read, later, pool, from, d, w),
    ensures
        end_at(h, cfg, l, l.acts.take(4), false) == Some(read + first_closing()),
        time_of(h, l.acts.take(4)) == later,
{
    lemma_closed(h, cfg, l, p, ch, read, pool, from, d, w, false);
    lemma_period_time(h, l.acts.take(4), read, later);
    lemma_period_end(h, cfg, l);
}

#[verifier::spinoff_prover]
proof fn lemma_period_end(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        l.acts.len() == 5,
        end_at(h, cfg, l, l.acts.take(3), false) is Some,
    ensures
        end_at(h, cfg, l, l.acts.take(4), false) == end_at(h, cfg, l, l.acts.take(3), false),
{
    hide(end_at);
    let a = l.acts.take(3);
    lemma_end_stays(h, cfg, l, a, l.acts[3], false);
    assert(l.acts.take(4) =~= a.push(l.acts[3]));
}

proof fn lemma_dropped(h: Seq<Ev>, cfg: SpecConfig, l: Life, p: SpecPlain, ch: Seq<u8>, read: u64, later: u64, pool: Seq<u8>, from: Addr,
    d: Seq<u8>, w: Seq<u8>)
    requires
        parted(h, cfg, l, p, ch, read, later, pool, from, d, w),
    ensures
        gone_ok(h, cfg, l, l.acts.take(4)),
        ending(h, cfg, l, l.acts.take(3)),
{
    lemma_closed(h, cfg, l, p, ch, read, pool, from, d, w, false);
    lemma_period_over(h, cfg, l, p, ch, read, later, pool, from, d, w);
}

/// The state goes where the history ends, after all that the connection took.
proof fn lemma_gone_at_end(h: Seq<Ev>, a: Seq<Act>)
    requires
        h.len() == 6,
        a.len() == 4 && a[3] == (Act::Tick { at: 5 }),
        a[0] matches Act::Opened { at, .. } && at == 3,
        a[1] is Tls,
        a[2] matches Act::Sent { at, .. } && at == 4,
    ensures
        gone_in(h, a, 6),
{
    assert(last_tick(a) == Some(5int));
    assert forall|i: int, b: int| 0 <= i < a.len() && #[trigger] takes(a[i], b) implies b < 6 by {
        assert(i == 0 || i == 1 || i == 2 || i == 3);
    }
}

proof fn lemma_parted_gone(h: Seq<Ev>, cfg: SpecConfig, l: Life, p: SpecPlain, ch: Seq<u8>, read: u64, later: u64, pool: Seq<u8>, from: Addr,
    d: Seq<u8>, w: Seq<u8>)
    requires
        parted(h, cfg, l, p, ch, read, later, pool, from, d, w),
    ensures
        gone_in(h, l.acts.take(4), 6),
{
    lemma_gone_at_end(h, l.acts.take(4));
}

proof fn lemma_last_acts(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        h.len() == 6 && h[5] is Clock,
        l.acts.len() == 5 && l.acts[2] is Sent && l.acts[3] == (Act::Tick { at: 5 }) && l.acts[4] == (Act::Gone { at: 6 }),
        ending(h, cfg, l, l.acts.take(3)),
        gone_ok(h, cfg, l, l.acts.take(4)),
        gone_in(h, l.acts.take(4), 6),
    ensures
        act_fine(h, cfg, l, l.acts.take(3), l.acts[3]),
        act_fine(h, cfg, l, l.acts.take(4), l.acts[4]),
{
    hide(gone_ok);
    assert(l.acts.take(3).last() == l.acts[2]);
    assert(l.acts.take(4).last() == l.acts[3]);
    lemma_tick_act(h, cfg, l, l.acts.take(3), 5);
    lemma_last_act(h, cfg, l, l.acts.take(4), 6);
}

proof fn lemma_tick_act(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int)
    requires
        a.len() > 0 && !(a.last() is Gone),
        ending(h, cfg, l, a),
        0 <= at < h.len() && h[at] is Clock,
    ensures
        act_fine(h, cfg, l, a, Act::Tick { at }),
{
    reveal(act_fine);
}

#[verifier::spinoff_prover]
proof fn lemma_last_act(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int)
    requires
        a.len() > 0 && !(a.last() is Gone),
        gone_ok(h, cfg, l, a),
        gone_in(h, a, at),
    ensures
        act_fine(h, cfg, l, a, Act::Gone { at }),
{
    reveal(act_fine);
}

proof fn lemma_parted_acts(h: Seq<Ev>, cfg: SpecConfig, l: Life, p: SpecPlain, ch: Seq<u8>, read: u64, later: u64, pool: Seq<u8>, from: Addr,
    d: Seq<u8>, w: Seq<u8>, n: nat)
    requires
        parted(h, cfg, l, p, ch, read, later, pool, from, d, w),
        plain_header(d, p),
        sealed_as(w, pool, p),
        opens_to(d, p.dcid, p, n),
    ensures
        acts_fine(h, cfg, l),
{
    lemma_alert_act_0(h, cfg, l, p, ch, read, pool, from, d, w, n);
    lemma_alert_act_1(h, cfg, l, p, ch, read, pool, from, d, w, n);
    lemma_alert_act_2(h, cfg, l, p, ch, read, pool, from, d, w, n);
    lemma_dropped(h, cfg, l, p, ch, read, later, pool, from, d, w);
    lemma_parted_gone(h, cfg, l, p, ch, read, later, pool, from, d, w);
    lemma_last_acts(h, cfg, l);
    reveal(acts_fine);
    assert forall|i: int| 0 <= i < l.acts.len() implies act_fine(h, cfg, l, l.acts.take(i), #[trigger] l.acts[i]) by {
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4);
    }
}

// ---------------------------------------------------------------------------------------------------------------------
// The whole account
// ---------------------------------------------------------------------------------------------------------------------

/// The one token given is the transport parameters'.
proof fn lemma_parted_tokens(h: Seq<Ev>, cfg: SpecConfig, l: Life, p: SpecPlain, ch: Seq<u8>, read: u64, later: u64, pool: Seq<u8>, from: Addr,
    d: Seq<u8>, w: Seq<u8>)
    requires
        parted(h, cfg, l, p, ch, read, later, pool, from, d, w),
        plain_header(d, p),
    ensures
        tokens_fine(h, cfg, l),
{
    lemma_alert_tp(h, cfg, l, p, ch, read, pool, from, d, w);
    lemma_parted_out(h, l, b_close(pool, p.scid));
    lemma_turn_draw(h);
    assert(cand_off(0) == 0);
    lemma_drawn_two(h, 6, Use::Id, pool, 2, 0);
    crate::critic::alert::lemma_first_given(h, cfg, l, pool, p.dcid);
    reveal(tokens_fine);
}

/// An act that is no datagram adds no frame sent.
proof fn lemma_unsent_last(h: Seq<Ev>, a: Seq<Act>)
    requires
        a.len() > 0 && !(a.last() is Sent),
    ensures
        frames_out(h, a) == frames_out(h, a.drop_last()),
{
    assert(frames_out(h, a) =~= frames_out(h, a.drop_last()));
}

/// A datagram of one packet that holds a close only, sent when nothing was, is all that was sent.
proof fn lemma_close_out(h: Seq<Ev>, a: Seq<Act>, q: quic::datagram::SpecOutPacket)
    requires
        a.len() > 0 && frames_out(h, a.drop_last()).len() == 0,
        a.last() == (Act::Sent { at: 4, ps: Seq::empty().push(q), gens: Seq::empty().push(0) }),
        q.frames.len() == 1 && q.frames[0] is ConnectionClose,
    ensures
        frames_out(h, a).len() == 1 && frames_out(h, a)[0].f is ConnectionClose,
{
    let ps = Seq::empty().push(q);
    assert(ps.last() == q && ps.drop_last().len() == 0);
    assert(frames_of(ev_now(h[4]), ev_peer(h[4]), ps.drop_last()).len() == 0);
}

proof fn lemma_parted_out(h: Seq<Ev>, l: Life, q: quic::datagram::SpecOutPacket)
    requires
        l.acts.len() == 5,
        l.acts[0] is Opened && l.acts[1] is Tls && l.acts[3] is Tick && l.acts[4] == (Act::Gone { at: 6 }),
        l.acts[2] == (Act::Sent { at: 4, ps: Seq::empty().push(q), gens: Seq::empty().push(0) }),
        q.frames.len() == 1 && q.frames[0] is ConnectionClose,
    ensures
        forall|i: int| 0 <= i < frames_out(h, l.acts).len() ==> (#[trigger] frames_out(h, l.acts)[i]).f is ConnectionClose,
{
    hide(frames_out);
    let a3 = l.acts.take(3);
    let a4 = l.acts.take(4);
    let b = l.acts.take(2);
    lemma_nothing_out(h, b);
    assert(l.acts.drop_last() =~= a4 && a4.drop_last() =~= a3 && a3.drop_last() =~= b);
    assert(a4.last() is Tick && a3.last() == l.acts[2]);
    lemma_unsent_last(h, l.acts);
    lemma_unsent_last(h, a4);
    lemma_close_out(h, a3, q);
}

proof fn lemma_parted_clocks(h: Seq<Ev>, cfg: SpecConfig, l: Life, p: SpecPlain, ch: Seq<u8>, read: u64, later: u64, pool: Seq<u8>, from: Addr,
    d: Seq<u8>, w: Seq<u8>)
    requires
        parted(h, cfg, l, p, ch, read, later, pool, from, d, w),
    ensures
        one_clock(h),
        clocks(h).len() == 2,
        tick_of(h, 3) == 1,
{
    reveal_with_fuel(tick_of, 6);
    reveal_with_fuel(clocks, 7);
    assert(tick_of(h, 0) == 0 && tick_of(h, 3) == 1 && tick_of(h, 4) == 1 && tick_of(h, 5) == 5);
    assert forall|at: int| 0 <= at < h.len() implies #[trigger] clock_ok(h, at) by {
        assert(at == 0 || at == 1 || at == 2 || at == 3 || at == 4 || at == 5);
    }
}

proof fn lemma_parted_ticks(l: Life)
    requires
        l.acts.len() == 5,
        l.acts[0] is Opened && l.acts[1] is Tls && l.acts[2] is Sent && l.acts[3] == (Act::Tick { at: 5 }) && l.acts[4] == (Act::Gone { at: 6 }),
    ensures
        until_tick(l, 5) == Some(l.acts.take(3)),
        forall|at: int| at != 5 ==> #[trigger] until_tick(l, at) is None,
{
    assert forall|i: int| 0 <= i < 5 && (#[trigger] l.acts[i]) is Tick implies i == 3 by {
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4);
    }
    assert(l.acts[3] == (Act::Tick { at: 5 }));
}

/// `life_ok`'s clauses about clock reads.
pub open spec fn ticks_fine(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    &&& forall|at: int| born(l) < at < h.len() && #[trigger] h[at] is Clock ==> until_tick(l, at) is Some
    &&& forall|at: int| 0 <= at < h.len() ==> ((#[trigger] h[at]) matches Ev::Clock { slept: Some(until), .. } ==> (until_tick(l, at)
        matches Some(a) ==> asleep_fine(h.take(at), cfg, l, a, until)))
}

#[verifier::opaque]
pub open spec fn asleep_fine(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>) -> bool {
    asleep_ok(h, cfg, l, a, until)
}

proof fn lemma_parted_wakes(h: Seq<Ev>, cfg: SpecConfig, l: Life, e: u64)
    requires
        h.len() == 6,
        h[1] matches Ev::Clock { slept, .. } && slept is None,
        !(h[0] is Clock) && !(h[2] is Clock) && !(h[3] is Clock) && !(h[4] is Clock),
        h[5] matches Ev::Clock { slept, .. } && slept == Some(Some(e)),
        born(l) == 3,
        until_tick(l, 5) == Some(l.acts.take(3)),
        asleep_fine(h.take(5), cfg, l, l.acts.take(3), Some(e)),
    ensures
        ticks_fine(h, cfg, l),
{
    assert forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Clock implies at == 1 || at == 5 by {
        assert(at == 0 || at == 1 || at == 2 || at == 3 || at == 4 || at == 5);
    }
}

proof fn lemma_parted_life(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        ticks_fine(h, cfg, l),
        l.acts.len() == 5,
        forall|i: int| 0 <= i < l.acts.len() ==> !((#[trigger] l.acts[i]) is Refused),
        forall|i: int| 0 <= i < 5 && i != 3 ==> !((#[trigger] l.acts[i]) is Tick),
        tokens_fine(h, cfg, l),
        !l.out.contains_key(3),
        acts_fine(h, cfg, l),
    ensures
        life_fine(h, cfg, l),
{
    assert(tokens_ok(h, cfg, l) && ids_drawn_for(h, l)) by {
        reveal(tokens_fine);
    }
    assert forall|i: int| 0 <= i < l.acts.len() implies act_ok(h, cfg, l, l.acts.take(i), #[trigger] l.acts[i]) by {
        reveal(acts_fine);
        reveal(act_fine);
    }
    assert forall|at: int| 0 <= at < h.len() implies ((#[trigger] h[at]) matches Ev::Clock { slept: Some(until), .. } ==> (until_tick(l, at)
        matches Some(a) ==> asleep_ok(h.take(at), cfg, l, a, until))) by {
        reveal(asleep_fine);
    }
    reveal(refused_live);
    reveal(life_fine);
}

proof fn lemma_parted_events(h: Seq<Ev>)
    requires
        h.len() == 6 && h[0] is Start,
        h[1] is Clock && h[2] is Rand && h[3] is Recv && h[4] is Sent && h[5] is Clock,
    ensures
        forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Recv ==> at == 3,
        forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Sent ==> at == 4,
{
    assert forall|at: int| 0 <= at < h.len() implies (#[trigger] h[at] is Recv ==> at == 3) && (h[at] is Sent ==> at == 4) by {
        assert(at == 0 || at == 1 || at == 2 || at == 3 || at == 4 || at == 5);
    }
}

#[verifier::opaque]
pub open spec fn heard(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>) -> bool {
    received_ok(h, cfg, ls, 3) && answered_ok(h, cfg, ls, 3)
}

proof fn lemma_parted_heard(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, p: SpecPlain)
    requires
        ls.len() == 1 && ls[0].acts.len() > 0 && born(ls[0]) == 3,
        h.len() > 3 && tick_of(h, 3) == 1,
        until_tick(ls[0], 1) is None,
        plain_header(ev_data(h[3]), p),
        crate::critic::hello::first_whole(h, cfg, ls[0], 3),
    ensures
        heard(h, cfg, ls),
{
    reveal(heard);
    lemma_no_name(h, cfg, ls, 3);
    lemma_received_by_birth(h, cfg, ls, 3);
}

proof fn lemma_parted_accounts(h: Seq<Ev>, cfg: SpecConfig, l: Life, ls: Seq<Life>)
    requires
        ls.len() == 1 && ls[0] == l,
        life_fine(h, cfg, l),
        l.acts.len() == 5 && takes(l.acts[2], 4),
        forall|i: int| 0 <= i < l.acts.len() ==> !(#[trigger] l.acts[i] is Pto),
        close_last(l),
        closes_first(h, cfg, l),
        gone_known(h, cfg, l),
        gone_waited(h, cfg, l),
        gone_kept(h, cfg, l),
        gone_took(h, cfg, l),
        crate::critic::first::none_piled(h, cfg, l),
        one_clock(h),
        clocks(h).len() == 2,
        heard(h, cfg, ls),
        h.len() == 6 && h[0] == (Ev::Start { cfg }),
        h[1] is Clock && h[2] is Rand && h[3] is Recv && h[4] is Sent && h[5] is Clock,
        woken_by(h, cfg, l),
        born(l) == 3,
        dgrams_spun(l),
        resets_unreplied(l),
    ensures
        accounts(h, cfg, ls),
{
    lemma_parted_events(h);
    assert(crate::critic::get::whole::received_fine(h, cfg, ls, 3)) by {
        reveal(heard);
        reveal(crate::critic::get::whole::received_fine);
    }
    assert(takes(l.acts[2], 4));
    assert(crate::critic::begun::one_a_turn(h) && born(l) == 3) by {
        reveal(crate::critic::begun::one_a_turn);
        assert forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Recv implies at >= 2 && h[at - 2] is Clock && h[at - 1] is Rand by {
            assert(at == 3);
        }
    }
    crate::critic::get::whole::lemma_accounts_is(h, cfg, l, ls);
}

/// What the acts are, five of them, gives of the clauses that ask only that.
proof fn lemma_parted_shape(h: Seq<Ev>, cfg: SpecConfig, l: Life, p: SpecPlain, ch: Seq<u8>, read: u64, later: u64, pool: Seq<u8>, from: Addr,
    d: Seq<u8>, w: Seq<u8>)
    requires
        parted(h, cfg, l, p, ch, read, later, pool, from, d, w),
    ensures
        close_last(l),
        crate::critic::first::only_hello(l),
        forall|i: int| 0 <= i < l.acts.len() ==> !(#[trigger] l.acts[i] is Pto),
{
    assert(close_last(l)) by {
        assert(l.acts[0] is Opened && l.acts[1] is Tls && l.acts[3] is Tick && l.acts[4] is Gone);
        crate::critic::shut::lemma_one_datagram(l, 2);
    }
    assert(crate::critic::first::only_hello(l)) by {
        assert(l.acts[0] is Opened && l.acts[0]->Opened_p == p && l.acts[1] is Tls && l.acts[2] is Sent && l.acts[3] is Tick && l.acts[4] is Gone);
    }
    assert forall|i: int| 0 <= i < l.acts.len() implies !(#[trigger] l.acts[i] is Pto) by {
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4);
        assert(l.acts[0] is Opened && l.acts[1] is Tls && l.acts[2] is Sent && l.acts[3] is Tick && l.acts[4] is Gone);
    }
}

/// It slept with its connection closed, and what went then had sent its close.
#[verifier::spinoff_prover]
proof fn lemma_parted_over(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        l.acts.len() == 5,
        l.acts[0] is Opened && l.acts[1] is Tls && l.acts[2] is Sent && l.acts[3] is Tick && l.acts[4] is Gone,
        l.acts[2] matches Act::Sent { ps, .. } && last_close(frames_of(0, arbitrary(), ps)) is Some && only_closes(ps),
    ensures
        woken_by(h, cfg, l),
        gone_known(h, cfg, l) && gone_waited(h, cfg, l) && gone_kept(h, cfg, l) && gone_took(h, cfg, l),
{
    hide(gone_took);
    hide(gone_kept);
    assert(woken_by(h, cfg, l)) by {
        assert forall|i: int| 0 <= i < l.acts.len() && #[trigger] l.acts[i] is Tick implies !works_on(l.acts, i) && forall|at: int| #[trigger]
            gone_else(h, l.acts.take(i), at) by {
            assert(i == 3);
            assert(!live_act(l.acts[3]) && !live_act(l.acts[4]));
            assert(closed_by_us(h, l.acts.take(3)) is Some) by {
                assert(l.acts.take(3).last() == l.acts[2]);
            }
            reveal(gone_else);
        }
        crate::critic::slept::lemma_no_wait(h, cfg, l);
    }
    assert(gone_known(h, cfg, l) && gone_waited(h, cfg, l) && gone_kept(h, cfg, l) && gone_took(h, cfg, l)) by {
        crate::critic::gone::lemma_closed_gone(h, cfg, l, 2);
        crate::critic::gone::lemma_close_alone(h, cfg, l);
        crate::critic::gone::lemma_took_none(h, cfg, l);
    }
}

/// Its life is fine, and its clocks are the run's two.
#[verifier::spinoff_prover]
proof fn lemma_parted_lived(h: Seq<Ev>, cfg: SpecConfig, l: Life, p: SpecPlain, ch: Seq<u8>, read: u64, later: u64, pool: Seq<u8>, from: Addr,
    d: Seq<u8>, w: Seq<u8>, n: nat)
    requires
        parted(h, cfg, l, p, ch, read, later, pool, from, d, w),
        plain_header(d, p),
        sealed_as(w, pool, p),
        opens_to(d, p.dcid, p, n),
    ensures
        life_fine(h, cfg, l),
        one_clock(h) && clocks(h).len() == 2 && tick_of(h, 3) == 1,
        until_tick(l, 1) is None,
{
    lemma_parted_acts(h, cfg, l, p, ch, read, later, pool, from, d, w, n);
    lemma_parted_tokens(h, cfg, l, p, ch, read, later, pool, from, d, w);
    lemma_parted_clocks(h, cfg, l, p, ch, read, later, pool, from, d, w);
    lemma_parted_ticks(l);
    lemma_sleeps(h, cfg, l, p, ch, read, later, pool, from, d, w);
    lemma_parted_wakes(h, cfg, l, (read + first_closing()) as u64);
    lemma_parted_life(h, cfg, l);
}

/// Its one datagram has no 1-RTT packet and no RESET_STREAM.
#[verifier::spinoff_prover]
proof fn lemma_parted_sent(h: Seq<Ev>, cfg: SpecConfig, l: Life, p: SpecPlain, ch: Seq<u8>, read: u64, later: u64, pool: Seq<u8>, from: Addr,
    d: Seq<u8>, w: Seq<u8>)
    requires
        parted(h, cfg, l, p, ch, read, later, pool, from, d, w),
    ensures
        dgrams_spun(l),
        resets_unreplied(l),
{
    crate::critic::asked::lemma_flat_spun(l);
    crate::critic::asked::lemma_never_reset(l);
}

#[verifier::spinoff_prover]
proof fn lemma_parted_run(h: Seq<Ev>, cfg: SpecConfig, l: Life, ls: Seq<Life>, p: SpecPlain, ch: Seq<u8>, read: u64, later: u64, pool: Seq<u8>,
    from: Addr, d: Seq<u8>, w: Seq<u8>, n: nat)
    requires
        parted(h, cfg, l, p, ch, read, later, pool, from, d, w),
        plain_header(d, p),
        sealed_as(w, pool, p),
        opens_to(d, p.dcid, p, n),
        ls.len() == 1 && ls[0] == l,
    ensures
        accounts(h, cfg, ls),
{
    lemma_parted_lived(h, cfg, l, p, ch, read, later, pool, from, d, w, n);
    lemma_parted_sent(h, cfg, l, p, ch, read, later, pool, from, d, w);
    crate::critic::get::opens::lemma_first_whole(h, cfg, l, 3, d, p, n);
    lemma_parted_heard(h, cfg, ls, p);
    lemma_parted_shape(h, cfg, l, p, ch, read, later, pool, from, d, w);
    crate::critic::first::lemma_hello_first(h, cfg, l);
    lemma_parted_over(h, cfg, l);
    lemma_parted_accounts(h, cfg, l, ls);
}

/// The master's account accepts the whole of a connection: Appendix A.2's packet, filled with 241 bytes that begin no ClientHello,
/// the alert, the closing period slept through, and the state dropped.
pub proof fn lemma_good_end(cfg: SpecConfig, read: u64, later: u64, pool: Seq<u8>, from: Addr, ch: Seq<u8>)
    requires
        ch.len() == 241,
        ch[0] != tls::codes::HT_CLIENT_HELLO,
        pool.len() == crate::io::RAND_POOL,
        server_tp_wf(b_params(cfg, pool, a_dcid())),
        long_enough(read, later),
    ensures
        accounts(c_run(cfg, read, later, pool, from, a_plain(ch), a_datagram(ch)), cfg, Seq::empty().push(c_life(cfg, a_plain(ch), ch, pool))),
{
    lemma_a_facts(ch);
    lemma_a_size(ch);
    lemma_a_opens_to(ch);
    lemma_a_plain_header(ch);
    lemma_good_end_to(cfg, read, later, pool, from, a_datagram(ch), a_plain(ch), ch, 1200);
}

proof fn lemma_c_parted(cfg: SpecConfig, read: u64, later: u64, pool: Seq<u8>, from: Addr, d: Seq<u8>, p: SpecPlain, ch: Seq<u8>, w: Seq<u8>)
    requires
        ch.len() == 241,
        ch[0] != tls::codes::HT_CLIENT_HELLO,
        pool.len() == crate::io::RAND_POOL,
        d.len() == 1200,
        p.kind is Initial && p.dcid.len() == 8 && p.scid.len() == 0,
        p.frames == seq![SpecFrame::Crypto { offset: 0, data: ch }],
        server_tp_wf(b_params(cfg, pool, p.dcid)),
        long_enough(read, later),
    ensures
        parted(
            answered_run(cfg, read, pool, from, d, w).push(woken(read, later)),
            cfg,
            c_life(cfg, p, ch, pool),
            p,
            ch,
            read,
            later,
            pool,
            from,
            d,
            w,
        ),
{
}

proof fn lemma_good_end_to(cfg: SpecConfig, read: u64, later: u64, pool: Seq<u8>, from: Addr, d: Seq<u8>, p: SpecPlain, ch: Seq<u8>, n: nat)
    requires
        ch.len() == 241,
        ch[0] != tls::codes::HT_CLIENT_HELLO,
        pool.len() == crate::io::RAND_POOL,
        d.len() == 1200,
        p.kind is Initial && p.dcid.len() == 8 && p.scid.len() == 0,
        p.frames == seq![SpecFrame::Crypto { offset: 0, data: ch }],
        server_tp_wf(b_params(cfg, pool, p.dcid)),
        plain_header(d, p),
        opens_to(d, p.dcid, p, n),
        long_enough(read, later),
    ensures
        accounts(c_run(cfg, read, later, pool, from, p, d), cfg, Seq::empty().push(c_life(cfg, p, ch, pool))),
{
    let w = rfc_protect_g(b_close(pool, p.scid), rfc_initial_keys(p.dcid).tx, false);
    let l = c_life(cfg, p, ch, pool);
    lemma_b_sealed(pool, p);
    lemma_c_parted(cfg, read, later, pool, from, d, p, ch, w);
    lemma_parted_run(c_run(cfg, read, later, pool, from, p, d), cfg, l, Seq::empty().push(l), p, ch, read, later, pool, from, d, w, n);
}

} // verus!
