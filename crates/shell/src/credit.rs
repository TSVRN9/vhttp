//! All the stream data a life sent was within the client's credit when it was sent (master clause B9, `master::credit_kept`; RFC 9000 §4.1,
//! §4.6). quictls says it of each connection after each transmit, over its own log (`log_credit`); a life received what the log has
//! (`told_by`) and sent what the connection logged (`logs_ok`), and only a transmit adds to what a life sent. A transmit adds datagrams
//! alone, so the credit at its end is the credit each of them was sent under. By induction over the run it is so of every life.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::exact::*;
use crate::heard::*;
#[cfg(verus_keep_ghost)]
use crate::heard_fold::*;
use crate::heard_step::*;
use crate::lives::*;
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::numbers::*;
use crate::outs::*;
use crate::theorem::*;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use quic::api_spec::credit::{no_data, within_credit};
#[cfg(verus_keep_ghost)]
use quic::api_spec::grants::{on_stream, rfc_high, rfc_high_all, rfc_max_data, rfc_max_stream_data, rfc_max_streams};
#[cfg(verus_keep_ghost)]
use quic::conn::sent_frames;
use quic::datagram::{PathId, SpecOutDatagram, SpecOutPacket};
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use quic::rfc_conn::log_frames;
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quic::streams::tx_init;
#[cfg(verus_keep_ghost)]
use quic::tp::rfc_transport_params;
use quic::tp::SpecTp;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_acts::{got_pkts, lemma_got_push};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_credit::{log_credit, plain_frames};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_step::transmit_step;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_tls::tls_fold;
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::glue::TlsCall;
use tls::flight::SpecTlsEvent;
#[cfg(verus_keep_ghost)]
use tls::rfc8446_run::params_in;

verus! {

// =====================================================================================================================
// The folds of limits.rs are quic's
// =====================================================================================================================

/// The frames alone.
pub open spec fn bare(fs: Seq<Fr>) -> Seq<SpecFrame> {
    Seq::new(fs.len(), |i: int| fs[i].f)
}

pub proof fn lemma_bare_cat(a: Seq<Fr>, b: Seq<Fr>)
    ensures
        bare(a + b) == bare(a) + bare(b),
{
    assert(bare(a + b) =~= bare(a) + bare(b));
}

pub proof fn lemma_limits(fs: Seq<Fr>, id: u64, two_way: bool, m: u64)
    ensures
        max_data(fs, m) == rfc_max_data(bare(fs), m),
        max_stream_data(fs, id, m) == rfc_max_stream_data(bare(fs), id, m),
        max_streams(fs, two_way, m) == rfc_max_streams(bare(fs), two_way, m),
    decreases fs.len(),
{
    if fs.len() > 0 {
        lemma_limits(fs.drop_last(), id, two_way, m);
        assert(bare(fs).drop_last() =~= bare(fs.drop_last()));
    }
}

pub proof fn lemma_high(fs: Seq<Fr>, id: u64)
    ensures
        high(fs, id) == rfc_high(bare(fs), id),
    decreases fs.len(),
{
    if fs.len() > 0 {
        lemma_high(fs.drop_last(), id);
        assert(bare(fs).drop_last() =~= bare(fs.drop_last()));
    }
}

pub proof fn lemma_high_all(fs: Seq<Fr>)
    ensures
        high_all(fs) == rfc_high_all(bare(fs)),
    decreases fs.len(),
{
    if fs.len() > 0 {
        let q = fs.drop_last();
        lemma_high_all(q);
        assert(bare(fs).drop_last() =~= bare(q));
        if let Some(id) = stream_of(fs.last().f) {
            lemma_high(fs, id);
            lemma_high(q, id);
        }
    }
}

/// More frames only raise what is counted.
proof fn lemma_high_more(a: Seq<SpecFrame>, b: Seq<SpecFrame>, id: u64)
    ensures
        rfc_high(a, id) <= rfc_high(a + b, id),
        rfc_high_all(a) <= rfc_high_all(a + b),
        on_stream(a, id) ==> on_stream(a + b, id),
    decreases b.len(),
{
    if b.len() == 0 {
        assert(a + b =~= a);
    } else {
        lemma_high_more(a, b.drop_last(), id);
        assert((a + b).drop_last() =~= a + b.drop_last());
    }
}

/// The same frames, whoever sent them when, are counted alike.
pub proof fn lemma_params_same(ev: Seq<SpecTlsEvent>)
    ensures
        peer_params(ev) == params_in(ev),
    decreases ev.len(),
{
    if ev.len() > 0 {
        lemma_params_same(ev.drop_last());
    }
}

// =====================================================================================================================
// One frame
// =====================================================================================================================

/// The credit that `ev` and the frames `g` gave holds the frames `fs`.
#[verifier::opaque]
pub open spec fn all_within(ev: Seq<SpecTlsEvent>, g: Seq<SpecFrame>, fs: Seq<SpecFrame>) -> bool {
    match params_in(ev) {
        Some(b) => match rfc_transport_params(b, true) {
            Ok(p) => within_credit(p, g, fs),
            Err(_) => no_data(fs),
        },
        None => no_data(fs),
    }
}

/// If all of `fs` is within the credit, a frame of it is, sent after those before it.
#[verifier::spinoff_prover]
proof fn lemma_frame_within(ev: Seq<SpecTlsEvent>, g: Seq<Fr>, fs: Seq<SpecFrame>, s: Seq<Fr>, x: Fr)
    requires
        all_within(ev, bare(g), fs),
        bare(s).push(x.f).is_prefix_of(fs),
    ensures
        frame_within(ev, g, s, x),
{
    if let SpecFrame::Stream { stream_id: id, offset, data, .. } = x.f {
        reveal(all_within);
        let sx = s.push(x);
        assert(bare(sx) =~= bare(s).push(x.f));
        let n = bare(sx).len() as int;
        assert(fs =~= bare(sx) + fs.skip(n)) by {
            assert(fs.take(n) =~= bare(sx));
        }
        lemma_high_more(bare(sx), fs.skip(n), id);
        assert(bare(sx).last() == x.f);
        assert(on_stream(fs, id));
        lemma_params_same(ev);
        lemma_high_all(sx);
        let t = their_tp(ev);
        assert(within_credit(t, bare(g), fs));
        assert(rfc_high(bare(sx), id) >= offset + data.len());
        lemma_limits(g, id, false, tx_init(id, t.initial_max_stream_data_bidi_local, t.initial_max_stream_data_uni));
        lemma_limits(g, id, false, t.initial_max_data);
        lemma_limits(g, id, false, t.initial_max_streams_uni);
    }
}

// =====================================================================================================================
// What a life received and sent is what its connection logged
// =====================================================================================================================

pub proof fn lemma_plain_cat(ps: Seq<quic::datagram::SpecPlain>, p: quic::datagram::SpecPlain)
    ensures
        plain_frames(ps.push(p)) == plain_frames(ps) + p.frames,
{
    assert(ps.push(p).drop_last() =~= ps);
}

/// The frames of the acts are those of the entries they are.
pub proof fn lemma_in_raw(h: Seq<Ev>, a: Seq<Act>)
    ensures
        bare(frames_in(h, a)) == plain_frames(got_pkts(raw(h, a))),
    decreases a.len(),
{
    if a.len() == 0 {
        assert(bare(frames_in(h, a)) =~= plain_frames(got_pkts(raw(h, a))));
    } else {
        let q = a.drop_last();
        lemma_in_raw(h, q);
        assert(raw(h, a) =~= raw(h, q).push(raw1(h, a.last())));
        lemma_got_push(raw(h, q), raw1(h, a.last()));
        if let Act::Opened { at, p, .. } = a.last() {
            lemma_plain_cat(got_pkts(raw(h, q)), p);
            let b = frs(p.kind, p.pn, time_of(h, a), ev_peer(h[at]), p.frames);
            lemma_bare_cat(frames_in(h, q), b);
            assert(bare(b) =~= p.frames);
        } else {
            assert(frames_in(h, a) =~= frames_in(h, q));
        }
    }
}

/// `norm` keeps every packet taken.
pub proof fn lemma_pkts_norm(x: Seq<TlsCall>)
    ensures
        got_pkts(norm(x)) == got_pkts(x),
    decreases x.len(),
{
    if x.len() > 0 {
        let (a, e) = (x.drop_last(), x.last());
        assert(a.push(e) =~= x);
        lemma_pkts_norm(a);
        lemma_norm_push(a, e);
        lemma_got_push(a, e);
        lemma_got_push(norm(a), plain(e, seen_in(a, e)));
    }
}

/// The frames of the acts are those of the packets the log took.
pub proof fn lemma_in_log(h: Seq<Ev>, chains: Seq<tls::config::SpecCertChain>, l: Life, log: Seq<TlsCall>)
    requires
        told_by(h, chains, l, log),
    ensures
        bare(frames_in(h, l.acts)) == plain_frames(got_pkts(log)),
{
    reveal(told_by);
    lemma_in_raw(h, l.acts);
    lemma_pkts_norm(raw(h, l.acts));
    lemma_pkts_norm(log);
}

/// TLS answered over the acts what it did over the log.
pub proof fn lemma_tls_log(h: Seq<Ev>, cfg: SpecConfig, l: Life, log: Seq<TlsCall>)
    requires
        told_by(h, cfg.chains, l, log),
    ensures
        tls(h, cfg, l, l.acts) == tls_fold(cfg.chains, l.tp, log),
{
    reveal(told_by);
    lemma_tls_raw(h, cfg, l, l.acts);
    lemma_fold_same(cfg.chains, l.tp, raw(h, l.acts), log);
}

pub proof fn lemma_bare_of(now: u64, to: Addr, ps: Seq<SpecOutPacket>)
    ensures
        bare(frames_of(now, to, ps)) == sent_frames(ps),
    decreases ps.len(),
{
    if ps.len() == 0 {
        assert(bare(frames_of(now, to, ps)) =~= sent_frames(ps));
    } else {
        let x = ps.last();
        lemma_bare_of(now, to, ps.drop_last());
        let b = frs(x.kind, x.pn, now, to, x.frames);
        lemma_bare_cat(frames_of(now, to, ps.drop_last()), b);
        assert(bare(b) =~= x.frames);
    }
}

/// The frames of the acts are those of the datagrams the connection logged.
pub proof fn lemma_out_log(h: Seq<Ev>, a: Seq<Act>, out: Seq<SpecOutDatagram>)
    requires
        sents(a) == out.map_values(|l: SpecOutDatagram| l.packets),
    ensures
        bare(frames_out(h, a)) == log_frames(out),
    decreases a.len(),
{
    let m = out.map_values(|l: SpecOutDatagram| l.packets);
    if a.len() == 0 {
        assert(out.len() == m.len());
        assert(bare(frames_out(h, a)) =~= log_frames(out));
    } else {
        let q = a.drop_last();
        if let Act::Sent { at, ps, .. } = a.last() {
            assert(m.len() == out.len() && m.last() == ps);
            assert(m.drop_last() =~= out.drop_last().map_values(|l: SpecOutDatagram| l.packets));
            assert(sents(a).drop_last() =~= sents(q));
            lemma_out_log(h, q, out.drop_last());
            lemma_bare_of(ev_now(h[at]), ev_peer(h[at]), ps);
            lemma_bare_cat(frames_out(h, q), frames_of(ev_now(h[at]), ev_peer(h[at]), ps));
        } else {
            lemma_out_log(h, q, out);
            assert(frames_out(h, a) =~= frames_out(h, q));
        }
    }
}

// =====================================================================================================================
// One life
// =====================================================================================================================

/// From act `n` on the life only sent.
pub open spec fn sends_from(a: Seq<Act>, n: int) -> bool {
    forall|i: int| n <= i < a.len() ==> (#[trigger] a[i]) is Sent
}

/// One datagram sent: nothing received, and more sent.
#[verifier::spinoff_prover]
proof fn lemma_sends_one(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        a.len() > 0,
        a.last() is Sent,
    ensures
        frames_in(h, a) == frames_in(h, a.drop_last()),
        tls(h, cfg, l, a) == tls(h, cfg, l, a.drop_last()),
        frames_out(h, a.drop_last()).is_prefix_of(frames_out(h, a)),
{
    assert(frames_in(h, a) =~= frames_in(h, a.drop_last()));
}

/// Sending changes nothing of what was received, and only adds to what was sent.
#[verifier::spinoff_prover]
pub proof fn lemma_sends_tail(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, m: int)
    requires
        0 <= n <= m <= a.len(),
        sends_from(a, n),
    ensures
        frames_in(h, a.take(m)) == frames_in(h, a),
        tls(h, cfg, l, a.take(m)).1 == tls(h, cfg, l, a).1,
        frames_out(h, a.take(m)).is_prefix_of(frames_out(h, a)),
    decreases a.len(),
{
    hide(tls);
    hide(frames_in);
    hide(frames_out);
    if m == a.len() {
        assert(a.take(m) =~= a);
    } else {
        let q = a.drop_last();
        assert(a.last() is Sent) by {
            assert(a[a.len() - 1] is Sent);
        }
        assert(sends_from(q, n)) by {
            assert forall|i: int| n <= i < q.len() implies (#[trigger] q[i]) is Sent by {
                assert(a[i] is Sent);
            }
        }
        lemma_sends_tail(h, cfg, l, q, n, m);
        assert(q.take(m) =~= a.take(m));
        lemma_sends_one(h, cfg, l, a);
    }
}

/// Frame `i` of packet `j` of `ps` comes right after those before it.
pub proof fn lemma_place(now: u64, to: Addr, ps: Seq<SpecOutPacket>, j: int, i: int)
    requires
        0 <= j < ps.len(),
        0 <= i < ps[j].frames.len(),
    ensures
        bare(frames_of(now, to, ps.take(j)) + frs(ps[j].kind, ps[j].pn, now, to, ps[j].frames.take(i))).push(ps[j].frames[i]).is_prefix_of(
            bare(frames_of(now, to, ps)),
        ),
    decreases ps.len(),
{
    let q = ps.drop_last();
    let (x, y) = (ps[j], frs(ps[j].kind, ps[j].pn, now, to, ps[j].frames.take(i)));
    if j == ps.len() - 1 {
        assert(ps.take(j) =~= q);
        let z = frames_of(now, to, q);
        assert(bare(z + y).push(x.frames[i]) =~= bare(frames_of(now, to, ps)).take(z.len() + i + 1));
    } else {
        assert(q.take(j) =~= ps.take(j));
        lemma_place(now, to, q, j, i);
        let s = bare(frames_of(now, to, ps.take(j)) + y).push(x.frames[i]);
        let (f, f0) = (frames_of(now, to, ps), frames_of(now, to, q));
        assert(bare(f).take(f0.len() as int) =~= bare(f0));
        assert(s =~= bare(f).take(s.len() as int)) by {
            assert(s =~= bare(f0).take(s.len() as int));
        }
    }
}

/// `e` and `f` begin `d`, which follows `o` in `all`.
pub proof fn lemma_after(o: Seq<Fr>, d: Seq<Fr>, all: Seq<Fr>, e: Seq<Fr>, f: SpecFrame)
    requires
        (o + d).is_prefix_of(all),
        bare(e).push(f).is_prefix_of(bare(d)),
    ensures
        bare(o + e).push(f).is_prefix_of(bare(all)),
{
    let (sx, ex) = (bare(o + e).push(f), bare(e).push(f));
    assert forall|x: int| 0 <= x < sx.len() implies sx[x] == bare(all)[x] by {
        assert((o + d)[x] == all[x]);
        if x >= o.len() {
            assert(ex[x - o.len()] == bare(d)[x - o.len()]);
        }
    }
    assert(sx =~= bare(all).take(sx.len() as int));
}

/// A datagram sent since the life last received is within the credit that holds all it sent.
#[verifier::spinoff_prover]
proof fn lemma_dgram_within(h: Seq<Ev>, cfg: SpecConfig, l: Life, n0: int, n: int)
    requires
        0 <= n0 <= n < l.acts.len(),
        sends_from(l.acts, n0),
        all_within(tls(h, cfg, l, l.acts).1, bare(frames_in(h, l.acts)), bare(frames_out(h, l.acts))),
    ensures
        l.acts[n] matches Act::Sent { at, ps, .. } ==> dgram_within(h, cfg, l, l.acts.take(n), ev_now(h[at]), ev_peer(h[at]), ps),
{
    let a = l.acts.take(n);
    if let Act::Sent { at, ps, .. } = l.acts[n] {
        let (now, to) = (ev_now(h[at]), ev_peer(h[at]));
        lemma_sends_tail(h, cfg, l, l.acts, n0, n);
        lemma_sends_tail(h, cfg, l, l.acts, n0, n + 1);
        let b = l.acts.take(n + 1);
        assert(b.drop_last() =~= a && b.last() == l.acts[n]);
        let (o, d, all) = (frames_out(h, a), frames_of(now, to, ps), frames_out(h, l.acts));
        assert(frames_out(h, b) == o + d);
        assert forall|j: int, i: int| 0 <= j < ps.len() && 0 <= i < ps[j].frames.len() implies frame_within(
            tls(h, cfg, l, a).1,
            frames_in(h, a),
            sent_before(h, a, now, to, ps, j, i),
            #[trigger] fr_at(ps, j, i),
        ) by {
            lemma_place(now, to, ps, j, i);
            let e = frames_of(now, to, ps.take(j)) + frs(ps[j].kind, ps[j].pn, now, to, ps[j].frames.take(i));
            let s = sent_before(h, a, now, to, ps, j, i);
            let f = ps[j].frames[i];
            assert(s =~= o + e);
            lemma_after(o, d, all, e, f);
            lemma_frame_within(tls(h, cfg, l, a).1, frames_in(h, a), bare(all), s, fr_at(ps, j, i));
        }
    }
}

/// What was sent stays within its credit as the life grows, and what is added is, if it is within the credit of all the life received.
#[verifier::spinoff_prover]
proof fn lemma_life_on(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life)
    requires
        credit_kept(h, cfg, l),
        l.acts.is_prefix_of(m.acts),
        l.tp == m.tp,
        ({
            ||| forall|i: int| l.acts.len() <= i < m.acts.len() ==> !((#[trigger] m.acts[i]) is Sent)
            ||| sends_from(m.acts, l.acts.len() as int) && all_within(tls(h, cfg, m, m.acts).1, bare(frames_in(h, m.acts)), bare(frames_out(h, m.acts)))
        }),
    ensures
        credit_kept(h, cfg, m),
{
    assert forall|n: int| 0 <= n < m.acts.len() implies ((#[trigger] m.acts[n]) matches Act::Sent { at, ps, .. } ==> dgram_within(
        h,
        cfg,
        m,
        m.acts.take(n),
        ev_now(h[at]),
        ev_peer(h[at]),
        ps,
    )) by {
        if n < l.acts.len() {
            assert(l.acts[n] == m.acts[n]);
            let a = l.acts.take(n);
            assert(a =~= m.acts.take(n));
            lemma_tls_raw(h, cfg, l, a);
            lemma_tls_raw(h, cfg, m, a);
            if let Act::Sent { at, ps, .. } = m.acts[n] {
                assert(dgram_within(h, cfg, l, a, ev_now(h[at]), ev_peer(h[at]), ps));
                assert forall|j: int, i: int| 0 <= j < ps.len() && 0 <= i < ps[j].frames.len() implies frame_within(
                    tls(h, cfg, m, a).1,
                    frames_in(h, a),
                    sent_before(h, a, ev_now(h[at]), ev_peer(h[at]), ps, j, i),
                    #[trigger] fr_at(ps, j, i),
                ) by {}
            }
        } else if m.acts[n] is Sent {
            lemma_dgram_within(h, cfg, m, l.acts.len() as int, n);
        }
    }
}

/// A life with no datagram more has none among the acts it gained.
pub proof fn lemma_none_sent(a: Seq<Act>, b: Seq<Act>, i: int)
    requires
        a.is_prefix_of(b),
        sents(a) == sents(b),
        a.len() <= i < b.len(),
    ensures
        !(b[i] is Sent),
    decreases b.len(),
{
    lemma_sents_len(a, b.drop_last());
    if i < b.len() - 1 {
        assert(a.is_prefix_of(b.drop_last())) by {
            assert(b.drop_last().take(a.len() as int) =~= b.take(a.len() as int));
        }
        assert(sents(b.drop_last()) =~= sents(a)) by {
            if b.last() is Sent {
                assert(sents(b).len() == sents(b.drop_last()).len() + 1);
            }
        }
        lemma_none_sent(a, b.drop_last(), i);
        assert(b.drop_last()[i] == b[i]);
    }
}

pub proof fn lemma_sents_len(a: Seq<Act>, b: Seq<Act>)
    requires
        a.is_prefix_of(b),
    ensures
        sents(a).len() <= sents(b).len(),
    decreases b.len(),
{
    if a.len() < b.len() {
        assert(a.is_prefix_of(b.drop_last())) by {
            assert(b.drop_last().take(a.len() as int) =~= b.take(a.len() as int));
        }
        lemma_sents_len(a, b.drop_last());
    } else {
        assert(a =~= b);
    }
}

// =====================================================================================================================
// Over the run
// =====================================================================================================================

/// After a transmit, all the connection of its slot has sent is within the credit in its log.
#[verifier::spinoff_prover]
pub proof fn lemma_slot_credit(old: SpecServer, slot: ConnId, now: u64, new: SpecServer)
    requires
        sent_ok(old, slot, now, new),
    ensures
        ({
            let q = new.slots[slot].q;
            log_credit(q.tls.cfg, q.tls.tp, q.log, q.h3s.conn.v_out_log())
        }),
{
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, slot, now, new, chain, paths);
    let k = new.hist.len() - old.hist.len();
    let q = new.slots[slot].q;
    assert(chain.last() == chain[k + 1]);
    reveal(transmit_step);
    if k > 0 && chain[k + 1] == chain[k] {
        assert(sent_at(new.hist, old.hist.len() as int, old.slots[slot], now, paths, chain, k - 1));
    } else {
        assert(transmit_step(chain[k], now, chain[k + 1], None, Seq::empty()));
    }
}

/// The same of the life that the slot leads.
#[verifier::spinoff_prover]
pub proof fn lemma_led_within(h: Seq<Ev>, cfg: SpecConfig, l: Life, q: SpecQuicServer, h1: Seq<Ev>)
    requires
        slot_told(h1, cfg, l, q),
        h1.is_prefix_of(h),
        sents(l.acts) == sent_log(q),
        log_credit(q.tls.cfg, q.tls.tp, q.log, q.h3s.conn.v_out_log()),
    ensures
        all_within(tls(h, cfg, l, l.acts).1, bare(frames_in(h, l.acts)), bare(frames_out(h, l.acts))),
{
    lemma_told_idle(h1, h, cfg.chains, l, l, q.log);
    lemma_in_log(h, cfg.chains, l, q.log);
    lemma_tls_log(h, cfg, l, q.log);
    lemma_out_log(h, l.acts, q.h3s.conn.v_out_log());
    reveal(log_credit);
    reveal(all_within);
}

pub open spec fn lives_within(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>) -> bool {
    forall|j: int| 0 <= j < ls.len() ==> credit_kept(h, cfg, #[trigger] ls[j])
}

/// A transmit writes to the life in its slot alone.
#[verifier::spinoff_prover]
proof fn lemma_transmit_alone(old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led)
    requires
        u is Transmit,
        world_ok(old, r.0),
        unit_ok(old, u, new),
    ensures
        ({
            let (w2, c) = (led_next(old, u, new, p, r).0, u->Transmit_slot);
            &&& w2.who.contains_key(c)
            &&& w2.who[c] == r.0.who[c]
            &&& forall|j: int| 0 <= j < w2.ls.len() && j != r.0.who[c] ==> (#[trigger] w2.ls[j]).acts == r.0.ls[j].acts
        }),
{
    let c = u->Transmit_slot;
    reveal(led_next);
    crate::h3_told::lemma_moved(old, u, new, r.0);
    reveal(moved_next);
    assert(old.slots.dom().contains(c));
    assert(r.0.who.dom().contains(c));
}

/// A transmit.
#[verifier::spinoff_prover]
proof fn lemma_transmit_within(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led)
    requires
        u is Transmit,
        world_ok(old, r.0),
        unit_ok(old, u, new),
        sends_told(new, led_next(old, u, new, p, r).0),
        new.hist.is_prefix_of(h),
        new.cfg == cfg,
        grows(r.0.ls, led_next(old, u, new, p, r).0.ls),
        lives_within(h, cfg, r.0.ls),
    ensures
        lives_within(h, cfg, led_next(old, u, new, p, r).0.ls),
{
    let w2 = led_next(old, u, new, p, r).0;
    let c = u->Transmit_slot;
    lemma_slot_credit(old, c, u->Transmit_now, new);
    crate::lifted::lemma_sent_step(old, u, new, p, r);
    let i = r.0.who[c];
    lemma_transmit_alone(old, u, new, p, r);
    let q = new.slots[c].q;
    assert(slot_told(new.hist, cfg, w2.ls[i], q)) by {
        reveal(heard_ok);
    }
    lemma_led_within(h, cfg, w2.ls[i], q, new.hist);
    assert forall|j: int| 0 <= j < w2.ls.len() implies credit_kept(h, cfg, #[trigger] w2.ls[j]) by {
        assert(life_grows(r.0.ls[j], w2.ls[j]));
        lemma_life_on(h, cfg, r.0.ls[j], w2.ls[j]);
    }
}

/// Any other unit.
#[verifier::spinoff_prover]
proof fn lemma_quiet_within(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led)
    requires
        !(u is Transmit),
        world_ok(old, r.0),
        unit_ok(old, u, new),
        grows(r.0.ls, led_next(old, u, new, p, r).0.ls),
        lives_within(h, cfg, r.0.ls),
    ensures
        lives_within(h, cfg, led_next(old, u, new, p, r).0.ls),
{
    let (ls, ls2) = (r.0.ls, led_next(old, u, new, p, r).0.ls);
    lemma_unit_silent(old, u, new, r.0);
    let w1 = acts_next(old, u, new, r.0);
    assert(ls2.len() == w1.ls.len() && forall|j: int| 0 <= j < ls2.len() ==> (#[trigger] ls2[j]).acts == w1.ls[j].acts) by {
        reveal(led_next);
    }
    assert forall|j: int| 0 <= j < ls2.len() implies credit_kept(h, cfg, #[trigger] ls2[j]) by {
        assert(sents(w1.ls[j].acts) == sents(ls2[j].acts));
        let l = if j < ls.len() { ls[j] } else { Life { acts: Seq::empty(), ..ls2[j] } };
        if j < ls.len() {
            assert(life_grows(ls[j], ls2[j]));
        }
        assert forall|i: int| l.acts.len() <= i < ls2[j].acts.len() implies !((#[trigger] ls2[j].acts[i]) is Sent) by {
            lemma_none_sent(l.acts, ls2[j].acts, i);
        }
        lemma_life_on(h, cfg, l, ls2[j]);
    }
}

/// What the run says of one unit, for `lemma_transmit_within` and `lemma_quiet_within`.
#[verifier::opaque]
pub open spec fn step_of(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, r: Led, r2: Led) -> bool {
    &&& world_ok(old, r.0)
    &&& unit_ok(old, u, new)
    &&& sends_told(new, r2.0)
    &&& new.hist.is_prefix_of(h)
    &&& new.cfg == cfg
    &&& grows(r.0.ls, r2.0.ls)
}

#[verifier::spinoff_prover]
pub proof fn lemma_step_of(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, i: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= i < units.len(),
    ensures
        step_of(h, cfg, run[i], units[i], run[i + 1], led_of(run, units, i), led_of(run, units, i + 1)),
{
    hide(server_ok_run);
    lemma_led_told(h, cfg, run, units, i);
    lemma_led_grown(h, cfg, run, units, i);
    crate::taken::lemma_prefix(h, cfg, run, units, i + 1);
    crate::compose::lemma_run_cfg(h, cfg, run, units, i + 1);
    reveal(step_of);
}

/// One unit.
#[verifier::spinoff_prover]
proof fn lemma_unit_within(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led)
    requires
        step_of(h, cfg, old, u, new, r, led_next(old, u, new, p, r)),
        lives_within(h, cfg, r.0.ls),
    ensures
        lives_within(h, cfg, led_next(old, u, new, p, r).0.ls),
{
    reveal(step_of);
    if u is Transmit {
        lemma_transmit_within(h, cfg, old, u, new, p, r);
    } else {
        lemma_quiet_within(h, cfg, old, u, new, p, r);
    }
}

/// At every view of a run.
#[verifier::spinoff_prover]
pub proof fn lemma_within_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        lives_within(h, cfg, led_of(run, units, k).0.ls),
    decreases k,
{
    hide(server_ok_run);
    if k > 0 {
        let i = k - 1;
        lemma_within_upto(h, cfg, run, units, i);
        lemma_step_of(h, cfg, run, units, i);
        lemma_unit_within(h, cfg, run[i], units[i], run[k], place_of(run, units, i), led_of(run, units, i));
    }
}

} // verus!
