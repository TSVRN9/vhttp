//! What a frame may carry after those sent before it, of the credit frames and the RESET_STREAM frames a life sent (part of master clause
//! B10, `master::frame_ok`): a limit given is never lowered (RFC 9000 §4.1, §4.6), nor given for a stream the client may not open; no frame
//! says that we are blocked; and a stream that was reset gets no data more and always the same reset (§3.3, §13.3), which names as its
//! final size the most sent (§4.5). quic and quictls say it of all a connection logged (`credit_rises`, `resets_final`, `resets_sized`); a
//! life sent what its connection logged. By induction over the run, as `id_nums`. docs/areas/cl-actok.md.
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::blind_rest::*;
use crate::came::*;
use crate::causes::lemma_transmit_acts;
use crate::credit::{bare, lemma_slot_credit, lemma_step_of, step_of};
use crate::exact::*;
use crate::heard::*;
use crate::heard_step::*;
use crate::id_nums::{flat, lemma_acts_flat, lemma_log_flat, lemma_sent_place, lemma_slot_log};
use crate::lives::*;
use crate::master::*;
use crate::numbers::*;
use crate::outs::*;
use crate::resets::resets_sent;
use crate::strip::same_life;
use crate::theorem::*;
use crate::wrote::*;
use quic::api_spec::conn_paths::tp_rest;
use quic::api_spec::grants::{lemma_high_le, rfc_high};
use quic::conn::sent_frames;
use quic::datagram::{SpecOutDatagram, SpecOutPacket};
use quic::frame::SpecFrame;
use quic::h3s_resets::{carries, most_sent, reset_then, resets_final, resets_sized};
use quic::rfc_close::credit_rises;
use quic::rfc_conn::log_frames;
use quic::route::ConnId;
use quic::streams::{ends_at, grant_at, max_data_after, max_stream_data_after, max_streams_after};
use quic::tp::{rfc_transport_params, SpecTp};
use quictls::api_spec::qs_credit::log_credit;

verus! {

// =====================================================================================================================
// The clauses
// =====================================================================================================================

/// Of the frame `f` sent after the frames `s`.
pub open spec fn frame_ordered(cfg: SpecConfig, s: Seq<Fr>, f: SpecFrame) -> bool {
    match f {
        SpecFrame::MaxData(m) => m >= max_data(s, cfg.params@.initial_max_data),
        SpecFrame::MaxStreamData { stream_id, max } => stream_id % 2 == 0 && !past_streams(cfg, s, stream_id) && max >= max_stream_data(s, stream_id, 0),
        SpecFrame::MaxStreams { bidi, max } => max >= max_streams(
            s,
            bidi,
            if bidi { cfg.params@.initial_max_streams_bidi } else { cfg.params@.initial_max_streams_uni },
        ),
        SpecFrame::DataBlocked(_) | SpecFrame::StreamDataBlocked { .. } | SpecFrame::StreamsBlocked { .. } => false,
        SpecFrame::Stream { stream_id, .. } => !reset_by(s, stream_id),
        SpecFrame::ResetStream { stream_id, error_code, final_size } => final_size == high(s, stream_id) && forall|i: int|
            0 <= i < s.len() ==> ((#[trigger] s[i]).f matches SpecFrame::ResetStream { stream_id: d, error_code: e, .. } ==> d == stream_id ==> e
                == error_code),
        _ => true,
    }
}

/// Every frame of the datagram `ps`, sent at `now` to `to` after the acts `a`.
#[verifier::opaque]
pub open spec fn dgram_ordered(h: Seq<Ev>, cfg: SpecConfig, a: Seq<Act>, now: u64, to: Addr, ps: Seq<SpecOutPacket>) -> bool {
    forall|j: int, i: int| 0 <= j < ps.len() && 0 <= i < ps[j].frames.len() ==> frame_ordered(
        cfg,
        sent_before(h, a, now, to, ps, j, i),
        (#[trigger] fr_at(ps, j, i)).f,
    )
}

/// Of every datagram of the life.
#[verifier::opaque]
pub open spec fn dgrams_ordered(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    forall|n: int| 0 <= n < l.acts.len() ==> ((#[trigger] l.acts[n]) matches Act::Sent { at, ps, .. } ==> dgram_ordered(
        h,
        cfg,
        l.acts.take(n),
        ev_now(h[at]),
        ev_peer(h[at]),
        ps,
    ))
}

// =====================================================================================================================
// The frames in order
// =====================================================================================================================

/// Of the frames `fs`, in the order they were sent: `reset_then` of any two, and each reset names the most sent before it.
pub open spec fn resets_in(fs: Seq<SpecFrame>) -> bool {
    &&& forall|x: int, y: int| 0 <= x < y < fs.len() ==> reset_then(#[trigger] fs[x], #[trigger] fs[y])
    &&& forall|y: int| 0 <= y < fs.len() ==> ((#[trigger] fs[y]) matches SpecFrame::ResetStream { stream_id, final_size, .. } ==> rfc_high(
        fs.take(y),
        stream_id,
    ) == final_size)
}

/// The datagrams `s` of a connection whose transport parameters TLS sent as `tp`.
#[verifier::opaque]
pub open spec fn in_order(tp: Seq<u8>, s: Seq<Seq<SpecOutPacket>>) -> bool {
    &&& rfc_transport_params(tp, false) matches Ok(u) ==> credit_rises(u, flat(s))
    &&& resets_in(flat(s))
}

/// Frame `x` of the packets `ps` is frame `f.1` of packet `f.0`.
proof fn lemma_frame_where(ps: Seq<SpecOutPacket>, x: int) -> (f: (int, int))
    requires
        0 <= x < sent_frames(ps).len(),
    ensures
        0 <= f.0 < ps.len() && 0 <= f.1 < ps[f.0].frames.len() && ps[f.0].frames[f.1] == sent_frames(ps)[x],
    decreases ps.len(),
{
    let r = sent_frames(ps.drop_last());
    if x < r.len() {
        lemma_frame_where(ps.drop_last(), x)
    } else {
        (ps.len() - 1, x - r.len())
    }
}

/// And each frame of a packet is somewhere.
proof fn lemma_frame_there(ps: Seq<SpecOutPacket>, i: int, j: int) -> (x: int)
    requires
        0 <= i < ps.len() && 0 <= j < ps[i].frames.len(),
    ensures
        0 <= x < sent_frames(ps).len() && sent_frames(ps)[x] == ps[i].frames[j],
    decreases ps.len(),
{
    let r = sent_frames(ps.drop_last());
    if i == ps.len() - 1 {
        r.len() + j
    } else {
        let x = lemma_frame_there(ps.drop_last(), i, j);
        assert(sent_frames(ps)[x] == r[x]);
        x
    }
}

/// The datagram of `log` that has frame `x`.
proof fn lemma_log_where(log: Seq<SpecOutDatagram>, x: int) -> (m: int)
    requires
        0 <= x < log_frames(log).len(),
    ensures
        0 <= m < log.len() && carries(log[m], log_frames(log)[x]),
        log_frames(log.take(m)).len() <= x < log_frames(log.take(m + 1)).len(),
    decreases log.len(),
{
    let q = log.drop_last();
    let r = log_frames(q);
    if x < r.len() {
        let m = lemma_log_where(q, x);
        assert(q.take(m) =~= log.take(m) && q.take(m + 1) =~= log.take(m + 1));
        m
    } else {
        let f = lemma_frame_where(log.last().packets, x - r.len());
        assert(log.last().packets[f.0].frames[f.1] == log_frames(log)[x]);
        assert(log.take(log.len() - 1) =~= q && log.take(log.len() as int) =~= log);
        log.len() - 1
    }
}

/// More datagrams, more frames, the first the same.
proof fn lemma_log_take(log: Seq<SpecOutDatagram>, m: int)
    requires
        0 <= m <= log.len(),
    ensures
        log_frames(log.take(m)).is_prefix_of(log_frames(log)),
    decreases log.len(),
{
    if m == log.len() {
        assert(log.take(m) =~= log);
    } else {
        lemma_log_take(log.drop_last(), m);
        assert(log.drop_last().take(m) =~= log.take(m));
    }
}

/// A frame that datagram `m` carries is among those of the first `m + 1`.
proof fn lemma_log_there(log: Seq<SpecOutDatagram>, m: int, f: SpecFrame) -> (x: int)
    requires
        0 <= m < log.len(),
        carries(log[m], f),
    ensures
        0 <= x < log_frames(log.take(m + 1)).len(),
        x < log_frames(log).len() && log_frames(log)[x] == f,
{
    let (i, j) = choose|i: int, j: int| 0 <= i < log[m].packets.len() && 0 <= j < log[m].packets[i].frames.len() && #[trigger] log[m].packets[i].frames[j] == f;
    let y = lemma_frame_there(log[m].packets, i, j);
    let q = log.take(m + 1);
    assert(q.last() == log[m]);
    let x = log_frames(q.drop_last()).len() + y;
    assert(log_frames(q)[x] == f);
    lemma_log_take(log, m + 1);
    x
}

/// The larger the frames' own ends, the larger the most.
proof fn lemma_high_ge(fs: Seq<SpecFrame>, id: u64, i: int)
    requires
        0 <= i < fs.len(),
    ensures
        quic::api_spec::grants::end_on(fs[i], id) <= rfc_high(fs, id),
    decreases fs.len(),
{
    if i < fs.len() - 1 {
        lemma_high_ge(fs.drop_last(), id, i);
    }
}

/// `resets_final` and `resets_sized` of a log, frame by frame.
#[verifier::spinoff_prover]
proof fn lemma_resets_in(log: Seq<SpecOutDatagram>)
    requires
        resets_final(log),
        resets_sized(log),
    ensures
        resets_in(log_frames(log)),
{
    let fs = log_frames(log);
    assert forall|x: int, y: int| 0 <= x < y < fs.len() implies reset_then(#[trigger] fs[x], #[trigger] fs[y]) by {
        lemma_two_resets(log, x, y);
    }
    assert forall|y: int| 0 <= y < fs.len() implies ((#[trigger] fs[y]) matches SpecFrame::ResetStream { stream_id, final_size, .. } ==> rfc_high(
        fs.take(y),
        stream_id,
    ) == final_size) by {
        if fs[y] is ResetStream {
            lemma_reset_size(log, y);
        }
    }
}

proof fn lemma_two_resets(log: Seq<SpecOutDatagram>, x: int, y: int)
    requires
        resets_final(log),
        0 <= x < y < log_frames(log).len(),
    ensures
        reset_then(log_frames(log)[x], log_frames(log)[y]),
{
    let (m, n) = (lemma_log_where(log, x), lemma_log_where(log, y));
    if m > n {
        lemma_log_take(log.take(m), n + 1);
        assert(log.take(m).take(n + 1) =~= log.take(n + 1));
        assert(false);
    }
    reveal(resets_final);
}

#[verifier::spinoff_prover]
proof fn lemma_reset_size(log: Seq<SpecOutDatagram>, y: int)
    requires
        resets_final(log),
        resets_sized(log),
        0 <= y < log_frames(log).len(),
        log_frames(log)[y] is ResetStream,
    ensures
        rfc_high(log_frames(log).take(y), log_frames(log)[y]->ResetStream_stream_id) == log_frames(log)[y]->ResetStream_final_size,
{
    let fs = log_frames(log);
    let f = fs[y];
    let (id, e) = (f->ResetStream_stream_id, f->ResetStream_final_size);
    let n = lemma_log_where(log, y);
    assert(most_sent(log, id, e)) by {
        reveal(resets_sized);
    }
    let q = fs.take(y);
    // the frame that got that far came before
    if e > 0 {
        reveal(most_sent);
        let (m, g) = choose|m: int, g: SpecFrame| 0 <= m < log.len() && #[trigger] carries(log[m], g) && ends_at(g, id, e);
        assert(m < n) by {
            reveal(resets_final);
            if m >= n {
                assert(reset_then(f, g));
            }
        }
        let x = lemma_log_there(log, m, g);
        lemma_log_take(log.take(n), m + 1);
        assert(log.take(n).take(m + 1) =~= log.take(m + 1));
        assert(q[x] == g);
        lemma_high_ge(q, id, x);
    }
    assert forall|x: int| 0 <= x < q.len() implies quic::api_spec::grants::end_on(#[trigger] q[x], id) <= e by {
        assert(q[x] == fs[x]);
        let m = lemma_log_where(log, x);
        lemma_end_within(log, id, e, m, fs[x]);
    }
    lemma_high_le(q, id, e as nat);
}

proof fn lemma_end_within(log: Seq<SpecOutDatagram>, id: u64, e: u64, m: int, g: SpecFrame)
    requires
        resets_sized(log),
        most_sent(log, id, e),
        0 <= m < log.len(),
        carries(log[m], g),
    ensures
        quic::api_spec::grants::end_on(g, id) <= e,
{
    if let SpecFrame::ResetStream { stream_id, final_size, .. } = g {
        if stream_id == id {
            assert(most_sent(log, id, final_size)) by {
                reveal(resets_sized);
            }
            reveal(most_sent);
            if final_size > 0 {
                let (z, c) = choose|z: int, c: SpecFrame| 0 <= z < log.len() && #[trigger] carries(log[z], c) && ends_at(c, id, final_size);
                assert(carries(log[z], c));
            }
        }
    } else {
        reveal(most_sent);
    }
}

// =====================================================================================================================
// One frame of a life
// =====================================================================================================================

/// The limits given, in quic's folds and in the master's.
proof fn lemma_given_same(s: Seq<Fr>, id: u64, b: bool, m: u64, w: nat)
    ensures
        max_data(s, m) == max_data_after(m, bare(s)),
        max_streams(s, b, m) == max_streams_after(b, m, bare(s)),
        max_stream_data(s, id, 0) <= max_stream_data_after(id, w, bare(s)),
        high(s, id) == rfc_high(bare(s), id),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_given_same(s.drop_last(), id, b, m, w);
        assert(bare(s).drop_last() =~= bare(s.drop_last()));
        assert(bare(s).last() == s.last().f);
    }
}

/// Frame `y` of all of them comes after `s`.
#[verifier::spinoff_prover]
proof fn lemma_one_ordered(cfg: SpecConfig, u: SpecTp, all: Seq<SpecFrame>, s: Seq<Fr>, f: SpecFrame)
    requires
        credit_rises(u, all),
        resets_in(all),
        tp_rest(u, cfg.params@),
        bare(s).push(f).is_prefix_of(all),
    ensures
        frame_ordered(cfg, s, f),
{
    let (p, y) = (bare(s), s.len() as int);
    assert(all[y] == f) by {
        assert(bare(s).push(f)[y] == f);
    }
    assert(all.take(y) =~= p);
    let w = |j: u64| if j % 4 == 0 { u.initial_max_stream_data_bidi_remote } else { u.initial_max_stream_data_uni } as nat;
    let m = |b: bool| if b { u.initial_max_streams_bidi } else { u.initial_max_streams_uni };
    assert(grant_at(u.initial_max_data, w, m, all, y));
    assert forall|i: int| 0 <= i < s.len() implies (#[trigger] s[i]).f == all[i] by {
        assert(p[i] == s[i].f);
    }
    match f {
        SpecFrame::MaxData(_) => {
            lemma_given_same(s, 0, true, u.initial_max_data, 0);
        },
        SpecFrame::MaxStreams { bidi, .. } => {
            lemma_given_same(s, 0, bidi, m(bidi), 0);
        },
        SpecFrame::MaxStreamData { stream_id: id, .. } => {
            lemma_given_same(s, id, id % 4 == 0, m(id % 4 == 0), w(id));
        },
        SpecFrame::ResetStream { stream_id: id, .. } => {
            lemma_given_same(s, id, true, 0, 0);
        },
        _ => {},
    }
}

/// Of a life whose datagrams are in order.
#[verifier::spinoff_prover]
proof fn lemma_life_ordered(h: Seq<Ev>, cfg: SpecConfig, l: Life, u: SpecTp)
    requires
        in_order(l.tp, sents(l.acts)),
        rfc_transport_params(l.tp, false) == Ok::<SpecTp, u64>(u),
        tp_rest(u, cfg.params@),
    ensures
        dgrams_ordered(h, cfg, l),
{
    reveal(in_order);
    reveal(dgrams_ordered);
    lemma_acts_flat(h, l.acts);
    let all = bare(frames_out(h, l.acts));
    assert forall|n: int| 0 <= n < l.acts.len() implies ((#[trigger] l.acts[n]) matches Act::Sent { at, ps, .. } ==> dgram_ordered(
        h,
        cfg,
        l.acts.take(n),
        ev_now(h[at]),
        ev_peer(h[at]),
        ps,
    )) by {
        if let Act::Sent { at, ps, .. } = l.acts[n] {
            let (a, now, to) = (l.acts.take(n), ev_now(h[at]), ev_peer(h[at]));
            assert forall|j: int, i: int| 0 <= j < ps.len() && 0 <= i < ps[j].frames.len() implies frame_ordered(
                cfg,
                sent_before(h, a, now, to, ps, j, i),
                (#[trigger] fr_at(ps, j, i)).f,
            ) by {
                lemma_sent_place(h, l.acts, n, j, i);
                lemma_one_ordered(cfg, u, all, sent_before(h, a, now, to, ps, j, i), ps[j].frames[i]);
            }
            reveal(dgram_ordered);
        }
    }
}

// =====================================================================================================================
// Over the run
// =====================================================================================================================

pub open spec fn lives_ordered(ls: Seq<Life>) -> bool {
    forall|j: int| 0 <= j < ls.len() ==> in_order((#[trigger] ls[j]).tp, sents(ls[j].acts))
}

/// After a transmit, the log of its slot is in order.
#[verifier::spinoff_prover]
proof fn lemma_slot_ordered(old: SpecServer, slot: ConnId, now: u64, new: SpecServer)
    requires
        sent_ok(old, slot, now, new),
        resets_final(new.slots[slot].q.h3s.conn.v_out_log()),
        resets_sized(new.slots[slot].q.h3s.conn.v_out_log()),
    ensures
        in_order(new.slots[slot].q.tls.tp, sent_log(new.slots[slot].q)),
{
    let q = new.slots[slot].q;
    lemma_slot_credit(old, slot, now, new);
    reveal(log_credit);
    let log = q.h3s.conn.v_out_log();
    lemma_log_flat(log);
    lemma_resets_in(log);
    reveal(in_order);
}

/// One unit: a transmit leaves the slot's life with its connection's log, any other sends nothing.
#[verifier::spinoff_prover]
proof fn lemma_unit_ordered(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led)
    requires
        step_of(h, cfg, old, u, new, r, led_next(old, u, new, p, r)),
        lives_ordered(r.0.ls),
        forall|c: ConnId| #[trigger] new.slots.contains_key(c) ==> resets_final(new.slots[c].q.h3s.conn.v_out_log()) && resets_sized(
            new.slots[c].q.h3s.conn.v_out_log(),
        ),
    ensures
        lives_ordered(led_next(old, u, new, p, r).0.ls),
{
    reveal(step_of);
    let (ls, w2) = (r.0.ls, led_next(old, u, new, p, r).0);
    if u is Transmit {
        let c = u->Transmit_slot;
        lemma_transmit_acts(old, u, new, p, r);
        lemma_transmit_slot(old, u, new, p, r);
        lemma_slot_ordered(old, c, u->Transmit_now, new);
        lemma_slot_log(old, u, new, p, r);
        assert forall|j: int| 0 <= j < w2.ls.len() implies in_order((#[trigger] w2.ls[j]).tp, sents(w2.ls[j].acts)) by {
            if j != r.0.who[c] {
                assert(in_order(ls[j].tp, sents(ls[j].acts)));
                assert(life_grows(ls[j], w2.ls[j]));
            }
        }
    } else {
        lemma_unit_silent(old, u, new, r.0);
        let w1 = acts_next(old, u, new, r.0);
        assert(w2.ls.len() == w1.ls.len() && forall|j: int| 0 <= j < w2.ls.len() ==> (#[trigger] w2.ls[j]).acts == w1.ls[j].acts) by {
            reveal(led_next);
        }
        assert forall|j: int| 0 <= j < w2.ls.len() implies in_order((#[trigger] w2.ls[j]).tp, sents(w2.ls[j].acts)) by {
            assert(sents(w1.ls[j].acts) == sents(w2.ls[j].acts));
            if j < ls.len() {
                assert(in_order(ls[j].tp, sents(ls[j].acts)));
                assert(life_grows(ls[j], w2.ls[j]));
            } else {
                assert(sents(w1.ls[j].acts) =~= Seq::<Seq<SpecOutPacket>>::empty());
                lemma_none_ordered(w2.ls[j].tp);
            }
        }
    }
}

proof fn lemma_none_ordered(tp: Seq<u8>)
    ensures
        in_order(tp, Seq::empty()),
{
    reveal(in_order);
}

/// The slot of a transmit is there after it, and TLS sent the parameters of the life it leads.
#[verifier::spinoff_prover]
proof fn lemma_transmit_slot(old: SpecServer, u: Unit, new: SpecServer, p: (int, int), r: Led)
    requires
        u is Transmit,
        world_ok(old, r.0),
        unit_ok(old, u, new),
        sends_told(new, led_next(old, u, new, p, r).0),
    ensures
        ({
            let (w2, c) = (led_next(old, u, new, p, r).0, u->Transmit_slot);
            &&& sent_ok(old, c, u->Transmit_now, new)
            &&& new.slots.contains_key(c)
            &&& w2.ls[r.0.who[c]].tp == new.slots[c].q.tls.tp
        }),
{
    let (w2, c) = (led_next(old, u, new, p, r).0, u->Transmit_slot);
    crate::lifted::lemma_sent_step(old, u, new, p, r);
    assert(w2.who.contains_key(c) && w2.who[c] == r.0.who[c]) by {
        reveal(led_next);
        crate::h3_told::lemma_moved(old, u, new, r.0);
        reveal(moved_next);
        assert(old.slots.dom().contains(c));
        assert(r.0.who.dom().contains(c));
    }
    assert(slot_told(new.hist, new.cfg, w2.ls[w2.who[c]], new.slots[c].q)) by {
        reveal(heard_ok);
    }
}

/// At every view of a run.
#[verifier::spinoff_prover]
proof fn lemma_ordered_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        lives_ordered(led_of(run, units, k).0.ls),
    decreases k,
{
    hide(server_ok_run);
    if k > 0 {
        let i = k - 1;
        lemma_ordered_upto(h, cfg, run, units, i);
        lemma_step_of(h, cfg, run, units, i);
        assert(resets_sent(run)) by {
            reveal(server_ok_run);
        }
        reveal(resets_sent);
        lemma_unit_ordered(h, cfg, run[i], units[i], run[k], place_of(run, units, i), led_of(run, units, i));
    }
}

/// Of the lives of a run.
#[verifier::spinoff_prover]
pub proof fn lemma_dgrams_ordered(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        lives_are(run, units, ls),
        0 <= j < ls.len(),
        all_came(h, cfg, ls[j]),
    ensures
        dgrams_ordered(h, cfg, ls[j]),
{
    hide(server_ok_run);
    assert(run_ok(h, cfg, run, units)) by {
        reveal(server_ok_run);
    }
    lemma_ordered_upto(h, cfg, run, units, units.len() as int);
    reveal(lives_are);
    let l = ls[j];
    assert(in_order(l.tp, sents(l.acts)));
    if l.acts.len() == 0 {
        reveal(dgrams_ordered);
    } else {
        reveal(all_came);
        assert(crate::came::came(h, cfg, l, l.acts.take(0), l.acts[0]));
        reveal(crate::tp_ids::ids_told);
        lemma_life_ordered(h, cfg, l, rfc_transport_params(l.tp, false)->Ok_0);
    }
}

// =====================================================================================================================
// With loss recovery's acts
// =====================================================================================================================

#[verifier::spinoff_prover]
pub proof fn lemma_ordered_whole(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life)
    requires
        same_life(l, m),
        dgrams_ordered(h, cfg, l),
    ensures
        dgrams_ordered(h, cfg, m),
{
    reveal(dgrams_ordered);
    assert forall|i: int| 0 <= i < m.acts.len() implies ((#[trigger] m.acts[i]) matches Act::Sent { at, ps, .. } ==> dgram_ordered(
        h,
        cfg,
        m.acts.take(i),
        ev_now(h[at]),
        ev_peer(h[at]),
        ps,
    )) by {
        if let Act::Sent { at, ps, .. } = m.acts[i] {
            let n = lemma_at(l, m, i);
            assert(l.acts[n] == m.acts[i]);
            let (a, b) = (l.acts.take(n), m.acts.take(i));
            lemma_folds(h, cfg, l, m, a, b);
            reveal(dgram_ordered);
            assert forall|j: int, x: int| 0 <= j < ps.len() && 0 <= x < ps[j].frames.len() implies frame_ordered(
                cfg,
                sent_before(h, b, ev_now(h[at]), ev_peer(h[at]), ps, j, x),
                (#[trigger] fr_at(ps, j, x)).f,
            ) by {
                assert(sent_before(h, b, ev_now(h[at]), ev_peer(h[at]), ps, j, x) == sent_before(h, a, ev_now(h[at]), ev_peer(h[at]), ps, j, x));
            }
        }
    }
}

/// Frame `x` of packet `j`.
pub proof fn lemma_ordered_frame(h: Seq<Ev>, cfg: SpecConfig, l: Life, n: int, j: int, x: int)
    requires
        dgrams_ordered(h, cfg, l),
        0 <= n < l.acts.len(),
        l.acts[n] is Sent,
        0 <= j < l.acts[n]->Sent_ps.len(),
        0 <= x < l.acts[n]->Sent_ps[j].frames.len(),
    ensures
        ({
            let (at, ps) = (l.acts[n]->Sent_at, l.acts[n]->Sent_ps);
            frame_ordered(cfg, sent_before(h, l.acts.take(n), ev_now(h[at]), ev_peer(h[at]), ps, j, x), ps[j].frames[x])
        }),
{
    reveal(dgrams_ordered);
    reveal(dgram_ordered);
    let (at, ps) = (l.acts[n]->Sent_at, l.acts[n]->Sent_ps);
    assert(dgram_ordered(h, cfg, l.acts.take(n), ev_now(h[at]), ev_peer(h[at]), ps));
    assert(fr_at(ps, j, x).f == ps[j].frames[x]);
}

} // verus!
