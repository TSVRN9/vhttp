//! The causes of the ACK and RETIRE_CONNECTION_ID frames a life sent (part of master clause B10, `master::causes_kept`; RFC 9000 §13.1,
//! §19.16): each packet acknowledged is one the life opened before, and each ID retired one the client gave or told us to retire. quictls
//! says it of each datagram over the connection's log (`dgram_told`); the log took what the life opened (`told_by`). By induction over the
//! run, as credit.rs.
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::credit::*;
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
use quic::ack::ack_contains;
#[cfg(verus_keep_ghost)]
use quic::api_spec::acks::retires;
use quic::datagram::{PathId, SpecOutDatagram, SpecOutPacket, SpecPlain};
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_acts::{got_pkts, lemma_got_push};
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_credit::plain_frames;
#[cfg(verus_keep_ghost)]
use quictls::api_spec::qs_told::{dgram_told, lemma_transmit_told, pkt_in, pkts_told, retire_in};
use quictls::api_spec::qs_view::SpecQuicServer;
use quictls::glue::TlsCall;
#[cfg(verus_keep_ghost)]
use quictls::qsg::sends::lemma_sent_transmit;

verus! {

// =====================================================================================================================
// One frame
// =====================================================================================================================

/// A packet the log of the acts took is one they opened.
proof fn lemma_opened(h: Seq<Ev>, a: Seq<Act>, j: int)
    requires
        0 <= j < got_pkts(raw(h, a)).len(),
    ensures
        was_opened(a, got_pkts(raw(h, a))[j].kind, got_pkts(raw(h, a))[j].pn),
    decreases a.len(),
{
    if a.len() > 0 {
        let q = a.drop_last();
        assert(raw(h, a) =~= raw(h, q).push(raw1(h, a.last())));
        lemma_got_push(raw(h, q), raw1(h, a.last()));
        let p = got_pkts(raw(h, a))[j];
        if j < got_pkts(raw(h, q)).len() {
            lemma_opened(h, q, j);
            let i = choose|i: int| 0 <= i < q.len() && ((#[trigger] q[i]) matches Act::Opened { p: x, .. } && x.kind == p.kind && x.pn == p.pn);
            assert(a[i] == q[i]);
        } else {
            assert(a[a.len() - 1] == a.last());
        }
    }
}

/// Where a frame of a packet is among all.
pub proof fn lemma_frame_place(ps: Seq<SpecPlain>, j: int, i: int) -> (n: int)
    requires
        0 <= j < ps.len(),
        0 <= i < ps[j].frames.len(),
    ensures
        0 <= n < plain_frames(ps).len(),
        plain_frames(ps)[n] == ps[j].frames[i],
    decreases ps.len(),
{
    if j == ps.len() - 1 {
        plain_frames(ps.drop_last()).len() + i
    } else {
        lemma_frame_place(ps.drop_last(), j, i)
    }
}

/// What the log says of a frame, the acts say.
proof fn lemma_frame_caused(h: Seq<Ev>, chains: Seq<tls::config::SpecCertChain>, l: Life, log: Seq<TlsCall>, k: PacketKind, f: SpecFrame)
    requires
        told_by(h, chains, l, log),
        pkts_told(got_pkts(log), k, f),
    ensures
        frame_caused(l.acts, frames_in(h, l.acts), k, f),
{
    let a = l.acts;
    let ps = got_pkts(log);
    assert(got_pkts(raw(h, a)) == ps) by {
        reveal(told_by);
        lemma_pkts_norm(raw(h, a));
        lemma_pkts_norm(log);
    }
    lemma_in_raw(h, a);
    match f {
        SpecFrame::Ack(x) => {
            assert forall|n: u64| #[trigger] ack_contains(x, n) implies was_opened(a, k, n) by {
                assert(pkt_in(ps, k, n));
                let j = choose|j: int| 0 <= j < ps.len() && (#[trigger] ps[j]).kind == k && ps[j].pn == n;
                lemma_opened(h, a, j);
            }
        },
        SpecFrame::RetireConnectionId(q) => {
            if q != 0 {
                let (j, i) = choose|j: int, i: int| 0 <= j < ps.len() && 0 <= i < ps[j].frames.len() && retires(#[trigger] ps[j].frames[i], q);
                let n = lemma_frame_place(ps, j, i);
                let g = frames_in(h, a);
                assert(bare(g)[n] == g[n].f);
                assert(retires(g[n].f, q));
            }
        },
        _ => {},
    }
}

// =====================================================================================================================
// One unit
// =====================================================================================================================

/// The datagrams of a transmit are each told by the log, which no transmit moves.
#[verifier::spinoff_prover]
proof fn lemma_chain_told(h: Seq<Ev>, n0: int, s0: SpecSlot, now: u64, paths: Seq<PathId>, chain: Seq<SpecQuicServer>, k: int, i: int)
    requires
        0 <= i <= k,
        forall|j: int| 0 <= j < k ==> #[trigger] sent_at(h, n0, s0, now, paths, chain, j),
    ensures
        chain[i].log == chain[0].log,
        chain[i].h3s.conn.v_out_log().len() == chain[0].h3s.conn.v_out_log().len() + i,
        forall|m: int| chain[0].h3s.conn.v_out_log().len() <= m < chain[i].h3s.conn.v_out_log().len() ==> dgram_told(
            chain[0].log,
            #[trigger] chain[i].h3s.conn.v_out_log()[m],
        ),
    decreases i,
{
    if i > 0 {
        lemma_chain_told(h, n0, s0, now, paths, chain, k, i - 1);
        assert(sent_at(h, n0, s0, now, paths, chain, i - 1));
        let d = ev_data(h[n0 + i - 1]);
        lemma_sent_transmit(chain[i - 1], now, chain[i], Some(paths[i - 1]), d);
        lemma_transmit_rx(chain[i - 1], now, chain[i], Some(paths[i - 1]), d);
        lemma_transmit_told(chain[i - 1], now, chain[i], paths[i - 1], d);
        let (b, c) = (chain[i - 1].h3s.conn.v_out_log(), chain[i].h3s.conn.v_out_log());
        assert(c == b.push(c.last()));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_slot_told(old: SpecServer, slot: ConnId, now: u64, new: SpecServer)
    requires
        sent_ok(old, slot, now, new),
    ensures
        ({
            let (a, q) = (old.slots[slot].q.h3s.conn.v_out_log(), new.slots[slot].q);
            forall|m: int| a.len() <= m < a.len() + new.hist.len() - old.hist.len() ==> dgram_told(q.log, #[trigger] q.h3s.conn.v_out_log()[m])
        }),
{
    let (chain, paths) = choose|chain: Seq<SpecQuicServer>, paths: Seq<PathId>| #[trigger] sends_chain(old, slot, now, new, chain, paths);
    let k = new.hist.len() - old.hist.len();
    lemma_chain_told(new.hist, old.hist.len() as int, old.slots[slot], now, paths, chain, k, k);
    assert(chain.last() == chain[k + 1]);
    if !(k > 0 && chain[k + 1] == chain[k]) {
        lemma_sent_transmit(chain[k], now, chain[k + 1], None, Seq::empty());
        lemma_transmit_rx(chain[k], now, chain[k + 1], None, Seq::empty());
    }
}

/// The acts a life gained by a transmit.
#[verifier::spinoff_prover]
proof fn lemma_more_caused(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, q0: SpecQuicServer, q: SpecQuicServer, n0: int, k: int, gs: Seq<Seq<nat>>)
    requires
        causes_kept(h, l),
        0 <= k,
        m.acts == l.acts + sent_acts(n0, q0, q, k, gs),
        told_by(h, cfg.chains, m, q.log),
        forall|x: int| q0.h3s.conn.v_out_log().len() <= x < q0.h3s.conn.v_out_log().len() + k ==> dgram_told(q.log, #[trigger] q.h3s.conn.v_out_log()[x]),
    ensures
        causes_kept(h, m),
{
    let xs = sent_acts(n0, q0, q, k, gs);
    let c = l.acts.len() as int;
    assert(sends_from(m.acts, c)) by {
        assert forall|i: int| c <= i < m.acts.len() implies (#[trigger] m.acts[i]) is Sent by {
            assert(m.acts[i] == xs[i - c]);
        }
    }
    assert forall|n: int| 0 <= n < m.acts.len() implies ((#[trigger] m.acts[n]) matches Act::Sent { ps, .. } ==> dgram_caused(h, m.acts.take(n), ps)) by {
        let a = m.acts.take(n);
        if n < c {
            assert(l.acts[n] == m.acts[n]);
            assert(a =~= l.acts.take(n));
        } else {
            let d = q.h3s.conn.v_out_log()[q0.h3s.conn.v_out_log().len() + (n - c)];
            assert(m.acts[n] == xs[n - c]);
            assert(dgram_told(q.log, d));
            lemma_sends_tail(h, cfg, m, m.acts, c, n);
            assert forall|j: int, i: int| 0 <= j < d.packets.len() && 0 <= i < d.packets[j].frames.len() implies frame_caused(
                a,
                frames_in(h, a),
                d.packets[j].kind,
                #[trigger] d.packets[j].frames[i],
            ) by {
                reveal(dgram_told);
                let (kd, f) = (d.packets[j].kind, d.packets[j].frames[i]);
                lemma_frame_caused(h, cfg.chains, m, q.log, kd, f);
                lemma_caused_cut(m.acts, n, c, frames_in(h, a), kd, f);
            }
        }
    }
}

/// What was opened by all the acts was by those before the sends.
proof fn lemma_caused_cut(b: Seq<Act>, n: int, c: int, g: Seq<Fr>, k: PacketKind, f: SpecFrame)
    requires
        0 <= c <= n <= b.len(),
        sends_from(b, c),
        frame_caused(b, g, k, f),
    ensures
        frame_caused(b.take(n), g, k, f),
{
    if let SpecFrame::Ack(x) = f {
        assert forall|pn: u64| #[trigger] ack_contains(x, pn) implies was_opened(b.take(n), k, pn) by {
            assert(was_opened(b, k, pn));
            let i = choose|i: int| 0 <= i < b.len() && ((#[trigger] b[i]) matches Act::Opened { p, .. } && p.kind == k && p.pn == pn);
            assert(i < c);
            assert(b.take(n)[i] == b[i]);
        }
    }
}

pub open spec fn lives_caused(h: Seq<Ev>, ls: Seq<Life>) -> bool {
    forall|j: int| 0 <= j < ls.len() ==> causes_kept(h, #[trigger] ls[j])
}

/// What a transmit does to the lives: its slot's life gained `sent_acts`, no other gained any, and that life is told of its connection.
#[verifier::spinoff_prover]
pub proof fn lemma_transmit_acts(old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led)
    requires
        u is Transmit,
        world_ok(old, r.0),
        unit_ok(old, u, new),
        sends_told(new, led_next(old, u, new, p, r).0),
    ensures
        ({
            let (w2, c, n) = (led_next(old, u, new, p, r).0, u->Transmit_slot, old.hist.len() as int);
            let i = r.0.who[c];
            &&& 0 <= i < w2.ls.len() && w2.ls.len() == r.0.ls.len()
            &&& slot_told(new.hist, new.cfg, w2.ls[i], new.slots[c].q)
            &&& forall|j: int| 0 <= j < w2.ls.len() ==> (#[trigger] w2.ls[j]).acts == if j == i {
                r.0.ls[j].acts + sent_acts(n, old.slots[c].q, new.slots[c].q, new.hist.len() - n, crate::sealed::unit_gens(old, c, u->Transmit_now, new))
            } else {
                r.0.ls[j].acts
            }
        }),
{
    let (w2, c) = (led_next(old, u, new, p, r).0, u->Transmit_slot);
    assert(old.slots.dom().contains(c));
    assert(r.0.who.dom().contains(c));
    reveal(led_next);
    crate::h3_told::lemma_moved(old, u, new, r.0);
    reveal(moved_next);
    assert(w2.who.contains_key(c) && w2.who[c] == r.0.who[c]);
    reveal(heard_ok);
}

/// The clause reads a life's acts alone.
proof fn lemma_same_acts(h: Seq<Ev>, l: Life, m: Life)
    requires
        causes_kept(h, l),
        l.acts == m.acts,
    ensures
        causes_kept(h, m),
{
}

/// A transmit.
#[verifier::spinoff_prover]
proof fn lemma_transmit_caused(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led)
    requires
        u is Transmit,
        step_of(h, cfg, old, u, new, r, led_next(old, u, new, p, r)),
        lives_caused(h, r.0.ls),
    ensures
        lives_caused(h, led_next(old, u, new, p, r).0.ls),
{
    reveal(step_of);
    let w2 = led_next(old, u, new, p, r).0;
    let c = u->Transmit_slot;
    lemma_slot_told(old, c, u->Transmit_now, new);
    let i = r.0.who[c];
    let (q0, q, n) = (old.slots[c].q, new.slots[c].q, old.hist.len() as int);
    let k = new.hist.len() - n;
    lemma_transmit_acts(old, u, new, p, r);
    lemma_told_idle(new.hist, h, cfg.chains, w2.ls[i], w2.ls[i], q.log);
    lemma_more_caused(h, cfg, r.0.ls[i], w2.ls[i], q0, q, n, k, crate::sealed::unit_gens(old, c, u->Transmit_now, new));
    assert forall|j: int| 0 <= j < w2.ls.len() implies causes_kept(h, #[trigger] w2.ls[j]) by {
        if j != i {
            lemma_same_acts(h, r.0.ls[j], w2.ls[j]);
        }
    }
}

/// Any other unit sends nothing.
#[verifier::spinoff_prover]
proof fn lemma_quiet_caused(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led)
    requires
        !(u is Transmit),
        step_of(h, cfg, old, u, new, r, led_next(old, u, new, p, r)),
        lives_caused(h, r.0.ls),
    ensures
        lives_caused(h, led_next(old, u, new, p, r).0.ls),
{
    reveal(step_of);
    let (ls, ls2) = (r.0.ls, led_next(old, u, new, p, r).0.ls);
    lemma_unit_silent(old, u, new, r.0);
    let w1 = acts_next(old, u, new, r.0);
    assert(ls2.len() == w1.ls.len() && forall|j: int| 0 <= j < ls2.len() ==> (#[trigger] ls2[j]).acts == w1.ls[j].acts) by {
        reveal(led_next);
    }
    assert forall|j: int| 0 <= j < ls2.len() implies causes_kept(h, #[trigger] ls2[j]) by {
        assert(sents(w1.ls[j].acts) == sents(ls2[j].acts));
        let a = if j < ls.len() { ls[j].acts } else { Seq::empty() };
        if j < ls.len() {
            assert(life_grows(ls[j], ls2[j]));
            assert(causes_kept(h, ls[j]));
        }
        let b = ls2[j].acts;
        assert forall|n: int| 0 <= n < b.len() implies ((#[trigger] b[n]) matches Act::Sent { ps, .. } ==> dgram_caused(h, b.take(n), ps)) by {
            if n < a.len() {
                assert(a[n] == b[n]);
                assert(a.take(n) =~= b.take(n));
            } else {
                lemma_none_sent(a, b, n);
            }
        }
    }
}

/// At every view of a run.
#[verifier::spinoff_prover]
pub proof fn lemma_caused_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        lives_caused(h, led_of(run, units, k).0.ls),
    decreases k,
{
    hide(server_ok_run);
    if k > 0 {
        let i = k - 1;
        lemma_caused_upto(h, cfg, run, units, i);
        lemma_step_of(h, cfg, run, units, i);
        let (p, r) = (place_of(run, units, i), led_of(run, units, i));
        if units[i] is Transmit {
            lemma_transmit_caused(h, cfg, run[i], units[i], run[k], p, r);
        } else {
            lemma_quiet_caused(h, cfg, run[i], units[i], run[k], p, r);
        }
    }
}

} // verus!
