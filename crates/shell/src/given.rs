//! The connection IDs a life gave its client, by number: the one its transport parameters name (0), and those of its NEW_CONNECTION_ID
//! frames. They are the draws of its connection, in order, and no two of those are equal; so no ID is given twice, each has a place of its
//! own in a draw, and each reset token beside one is the static key's (`master::tokens_ok`, `master::ids_drawn_for`). By induction over the run.
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::compose::lemma_new_slot_accepted;
#[cfg(verus_keep_ghost)]
use crate::drawn::{lemma_sent_drawn, slots_drawn};
use crate::exact::*;
#[cfg(verus_keep_ghost)]
use crate::heard_step::{heard_ok, slot_told};
use crate::issued::*;
use crate::lives::*;
use crate::master::*;
use crate::outs::*;
use crate::theorem::*;
use crate::wrote::*;
#[cfg(verus_keep_ghost)]
use quic::conn::{frames_drawn, packet_drawn};
use quic::datagram::SpecOutPacket;
use quic::frame::SpecFrame;
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quic::stateless::rfc_reset_token;
#[cfg(verus_keep_ghost)]
use quic::tp::rfc_transport_params;
#[cfg(verus_keep_ghost)]
use quictls::api::tp_token;
#[cfg(verus_keep_ghost)]
use quictls::drawn::draws_of;

verus! {

// =====================================================================================================================
// What one life gave
// =====================================================================================================================

/// Every NEW_CONNECTION_ID frame of the acts `a` gives an ID of `g`, under its number there.
pub open spec fn acts_by(g: Seq<Seq<u8>>, a: Seq<Act>) -> bool {
    forall|i: int, k: int| #![trigger a[i]->Sent_ps[k]]
        0 <= i < a.len() && a[i] is Sent && 0 <= k < a[i]->Sent_ps.len() ==> frames_drawn(g, a[i]->Sent_ps[k].frames)
}

/// The parameters `tp` name `c` as our connection ID, with the token `key` gives it.
pub open spec fn tp_by(key: Seq<u8>, tp: Seq<u8>, c: Seq<u8>) -> bool {
    rfc_transport_params(tp, false) matches Ok(t) && t.initial_source_connection_id == Some(c) && tp_token(t, key)
}

/// Life `l` gave the IDs `g`, all different, each under its number, the first in its transport parameters; and `l.ids` has the first's draw.
#[verifier::opaque]
pub open spec fn given_by(h: Seq<Ev>, cfg: SpecConfig, l: Life, g: Seq<Seq<u8>>) -> bool {
    &&& g.len() > 0 && g.no_duplicates()
    &&& tp_by(cfg.reset_key, l.tp, g[0])
    &&& acts_by(g, l.acts)
    &&& l.ids.contains_key(0) && id_made_at(h, g[0], l.ids[0])
}

#[verifier::opaque]
pub open spec fn has_given(h: Seq<Ev>, cfg: SpecConfig, l: Life) -> bool {
    exists|g: Seq<Seq<u8>>| #[trigger] given_by(h, cfg, l, g)
}

/// The frame `f` is one of packet `a[m]->Sent_ps[k]`.
pub open spec fn frame_at(a: Seq<Act>, m: int, k: int, n: int, f: SpecFrame) -> bool {
    0 <= m < a.len() && a[m] is Sent && 0 <= k < a[m]->Sent_ps.len() && 0 <= n < a[m]->Sent_ps[k].frames.len() && a[m]->Sent_ps[k].frames[n] == f
}

proof fn lemma_dgram_frame(now: u64, to: Addr, ps: Seq<SpecOutPacket>, i: int) -> (r: (int, int))
    requires
        0 <= i < frames_of(now, to, ps).len(),
    ensures
        0 <= r.0 < ps.len() && 0 <= r.1 < ps[r.0].frames.len() && ps[r.0].frames[r.1] == frames_of(now, to, ps)[i].f,
    decreases ps.len(),
{
    let p = ps.drop_last();
    let n = frames_of(now, to, p).len() as int;
    if i < n {
        lemma_dgram_frame(now, to, p, i)
    } else {
        (ps.len() - 1, i - n)
    }
}

/// A frame sent is in a packet of one of the acts.
pub proof fn lemma_out_frame(h: Seq<Ev>, a: Seq<Act>, i: int) -> (r: (int, int, int))
    requires
        0 <= i < frames_out(h, a).len(),
    ensures
        frame_at(a, r.0, r.1, r.2, frames_out(h, a)[i].f),
    decreases a.len(),
{
    let p = a.drop_last();
    let n = frames_out(h, p).len() as int;
    if i < n {
        lemma_out_frame(h, p, i)
    } else {
        let x = a[a.len() - 1];
        let r = lemma_dgram_frame(ev_now(h[x->Sent_at]), ev_peer(h[x->Sent_at]), x->Sent_ps, i - n);
        (a.len() - 1, r.0, r.1)
    }
}

/// An ID given has the number it has in `g`.
proof fn lemma_given_num(h: Seq<Ev>, cfg: SpecConfig, l: Life, g: Seq<Seq<u8>>, n: u64, c: Seq<u8>)
    requires
        given_by(h, cfg, l, g),
        id_given(h, l, n, c),
    ensures
        n < g.len() && g[n as int] == c,
        n == 0 || exists|m: int, k: int, x: int, f: SpecFrame| #[trigger] frame_at(l.acts, m, k, x, f) && f is NewConnectionId && f->NewConnectionId_seq == n
            && f->NewConnectionId_cid == c,
{
    reveal(given_by);
    if exists|i: int| 0 <= i < frames_out(h, l.acts).len() && ((#[trigger] frames_out(h, l.acts)[i]).f matches SpecFrame::NewConnectionId {
        seq: q,
        cid,
        ..
    } && q == n && cid == c) {
        let i = choose|i: int| 0 <= i < frames_out(h, l.acts).len() && ((#[trigger] frames_out(h, l.acts)[i]).f matches SpecFrame::NewConnectionId {
            seq: q,
            cid,
            ..
        } && q == n && cid == c);
        let (m, k, x) = lemma_out_frame(h, l.acts, i);
        let f = frames_out(h, l.acts)[i].f;
        assert(frame_at(l.acts, m, k, x, f));
        assert(frames_drawn(g, l.acts[m]->Sent_ps[k].frames));
        assert(quic::conn::frame_drawn(g, l.acts[m]->Sent_ps[k].frames[x]));
    }
}

/// `tokens_ok`.
#[verifier::spinoff_prover]
pub proof fn lemma_tokens_ok(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        has_given(h, cfg, l),
        all_fresh(h, cfg, l),
    ensures
        tokens_ok(h, cfg, l),
{
    reveal(has_given);
    let g = choose|g: Seq<Seq<u8>>| #[trigger] given_by(h, cfg, l, g);
    assert forall|cid: Seq<u8>, x: Seq<u8>| #[trigger] token_given(h, l, cid, x) implies x == rfc_reset_token(cfg.reset_key, cid) by {
        if exists|i: int| 0 <= i < frames_out(h, l.acts).len() && ((#[trigger] frames_out(h, l.acts)[i]).f matches SpecFrame::NewConnectionId {
            cid: c,
            reset_token,
            ..
        } && c == cid && reset_token == x) {
            let i = choose|i: int| 0 <= i < frames_out(h, l.acts).len() && ((#[trigger] frames_out(h, l.acts)[i]).f matches SpecFrame::NewConnectionId {
                cid: c,
                reset_token,
                ..
            } && c == cid && reset_token == x);
            let (m, k, n) = lemma_out_frame(h, l.acts, i);
            assert(fresh_ok(h, cfg, l, l.acts[m]->Sent_at, l.acts[m]->Sent_ps[k]));
            assert(l.acts[m]->Sent_ps[k].frames[n] is NewConnectionId);
        } else {
            reveal(given_by);
        }
    }
    assert forall|m: u64, n: u64, c: Seq<u8>| #[trigger] id_given(h, l, m, c) && #[trigger] id_given(h, l, n, c) implies m == n by {
        lemma_given_num(h, cfg, l, g, m, c);
        lemma_given_num(h, cfg, l, g, n, c);
        reveal(given_by);
    }
}

/// `ids_drawn_for`.
#[verifier::spinoff_prover]
pub proof fn lemma_ids_drawn_for(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        has_given(h, cfg, l),
        ids_placed(h, l),
        ranges_apart(seq![l]),
    ensures
        ids_drawn_for(h, l),
{
    reveal(has_given);
    let g = choose|g: Seq<Seq<u8>>| #[trigger] given_by(h, cfg, l, g);
    assert forall|n: u64, c: Seq<u8>| #[trigger] id_given(h, l, n, c) implies l.ids.contains_key(n) && id_made_at(h, c, l.ids[n]) by {
        lemma_given_num(h, cfg, l, g, n, c);
        if n == 0 {
            reveal(given_by);
        } else {
            let (m, k, x, f) = choose|m: int, k: int, x: int, f: SpecFrame| #[trigger] frame_at(l.acts, m, k, x, f) && f is NewConnectionId
                && f->NewConnectionId_seq == n && f->NewConnectionId_cid == c;
            assert(ids_placed_in(h, l, l.acts[m]->Sent_ps[k]));
            assert(l.acts[m]->Sent_ps[k].frames[x] == f);
            assert(l.ids.dom().contains(n));
        }
    }
    let ls = seq![l];
    assert forall|m: u64, n: u64| m != n && #[trigger] l.ids.contains_key(m) && #[trigger] l.ids.contains_key(n) implies l.ids[m] != l.ids[n] by {
        assert(ls[0] == l);
        assert(ls[0].ids.dom().contains(m) && ls[0].ids.dom().contains(n));
    }
}

// =====================================================================================================================
// One unit on
// =====================================================================================================================

/// The life `m`, which `l` became: what it sent since are IDs of `g2`, which begins with `g`.
#[verifier::spinoff_prover]
proof fn lemma_given_on(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, g: Seq<Seq<u8>>, g2: Seq<Seq<u8>>)
    requires
        given_by(h, cfg, l, g),
        life_grows(l, m),
        g.len() <= g2.len() && g2.no_duplicates(),
        forall|n: int| 0 <= n < g.len() ==> #[trigger] g2[n] == g[n],
        forall|i: int, k: int| #![trigger m.acts[i]->Sent_ps[k]]
            l.acts.len() <= i < m.acts.len() && m.acts[i] is Sent && 0 <= k < m.acts[i]->Sent_ps.len() ==> frames_drawn(g, m.acts[i]->Sent_ps[k].frames),
    ensures
        given_by(h, cfg, m, g2),
{
    reveal(given_by);
    assert forall|i: int, k: int| #![trigger m.acts[i]->Sent_ps[k]]
        0 <= i < m.acts.len() && m.acts[i] is Sent && 0 <= k < m.acts[i]->Sent_ps.len() implies frames_drawn(g2, m.acts[i]->Sent_ps[k].frames) by {
        if i < l.acts.len() {
            assert(m.acts.take(l.acts.len() as int)[i] == l.acts[i]);
            assert(l.acts[i]->Sent_ps[k] == m.acts[i]->Sent_ps[k]);
        }
        let fs = m.acts[i]->Sent_ps[k].frames;
        assert(frames_drawn(g, fs));
        assert forall|x: int| 0 <= x < fs.len() implies quic::conn::frame_drawn(g2, #[trigger] fs[x]) by {
            assert(quic::conn::frame_drawn(g, fs[x]));
        }
    }
    assert(l.ids.dom().contains(0));
    assert(l.ids.contains_pair(0, l.ids[0]));
    assert(m.ids.contains_pair(0, l.ids[0]));
}

/// What the run says of one unit and the lives before and after it.
#[verifier::opaque]
pub open spec fn unit_led(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World) -> bool {
    &&& unit_ok(old, u, new)
    &&& old.cfg == cfg && new.hist.is_prefix_of(h)
    &&& old.hist.is_prefix_of(new.hist)
    &&& u is Transmit || logs_same(old, new)
    &&& slots_drawn(old)
    &&& world_ok(old, w) && world_ok(new, w2)
    &&& grows(w.ls, w2.ls)
    &&& sends_new(old, new, w, w2)
    &&& exists|e: Option<ConnId>, off: (spec_fn(int) -> int, (int, int))| #[trigger] unit_issued(old, new, e, off)
    &&& forall|c: ConnId| #[trigger] w2.who.contains_key(c) ==> slot_after(h, w2.ls[w2.who[c]], new.slots[c].q)
    &&& forall|j: int| w.ls.len() <= j < w2.ls.len() ==> #[trigger] led(w2, j)
}

/// Of the connection `q` that leads life `l`: its IDs differ, `l.ids` has the draw of the first, and `l.tp` is what its TLS sends.
#[verifier::opaque]
pub open spec fn slot_after(h: Seq<Ev>, l: Life, q: quictls::api_spec::qs_view::SpecQuicServer) -> bool {
    &&& ids_differ(q) && l.tp == q.tls.tp
    &&& draws_of(q).len() > 0 ==> l.ids.contains_key(0) && id_made_at(h, draws_of(q)[0], l.ids[0])
}

/// The lives of a view: each led one gave the draws of its connection.
#[verifier::opaque]
pub open spec fn all_given(h: Seq<Ev>, cfg: SpecConfig, s: SpecServer, w: World) -> bool {
    &&& forall|c: ConnId| #[trigger] w.who.contains_key(c) ==> given_by(h, cfg, w.ls[w.who[c]], draws_of(s.slots[c].q))
    &&& forall|j: int| 0 <= j < w.ls.len() ==> has_given(h, cfg, #[trigger] w.ls[j])
}

/// The life of a slot the unit made.
#[verifier::spinoff_prover]
proof fn lemma_given_new(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        unit_led(h, cfg, old, u, new, w, w2),
        w2.who.contains_key(c),
        !w.who.contains_key(c),
    ensures
        given_by(h, cfg, w2.ls[w2.who[c]], draws_of(new.slots[c].q)),
{
    reveal(unit_led);
    let (l, q) = (w2.ls[w2.who[c]], new.slots[c].q);
    assert(new.slots.dom().contains(c) && !old.slots.dom().contains(c)) by {
        assert(w2.who.dom().contains(c) && !w.who.dom().contains(c));
    }
    let (d, now, rnd, tp, ev) = lemma_new_slot_accepted(old, u, new, c);
    quictls::api_spec::qs_tp::lemma_tp_first(d, 0, now, rnd, tp, q, ev);
    assert(rnd.conn.subrange(8, 24) == cfg.reset_key) by {
        lemma_keyed_key(old, u, new, c, rnd);
    }
    reveal(slot_after);
    assert(slot_after(h, l, q));
    // a life there was is led by a slot there was, or by none
    assert forall|i: int| 0 <= i < l.acts.len() implies !(#[trigger] l.acts[i] is Sent) by {
        if l.acts[i] is Sent {
            lemma_new_silent(old, new, w, w2, c, i);
        }
    }
    reveal(given_by);
}

/// The reset key is where `accept` reads it.
proof fn lemma_keyed_key(old: SpecServer, u: Unit, new: SpecServer, c: ConnId, r: quictls::api_spec::qs_view::SpecRand)
    requires
        unit_ok(old, u, new),
        new.slots.contains_key(c),
        !old.slots.contains_key(c),
        u matches Unit::Datagram { rnd, .. } && r == rand_keyed(rnd, old.cfg.reset_key),
    ensures
        r.conn.subrange(8, 24) == old.cfg.reset_key,
{
    if let Unit::Datagram { d, from, now, rnd } = u {
        assert(dispatch_ok(old, d, from, now, rnd, new));
        assert(accepted(old, d, from, now, rnd, new));
        assert(r.conn.subrange(8, 24) =~= old.cfg.reset_key);
    }
}

/// It sent nothing yet.
#[verifier::spinoff_prover]
proof fn lemma_new_silent(old: SpecServer, new: SpecServer, w: World, w2: World, c: ConnId, i: int)
    requires
        world_ok(old, w),
        world_ok(new, w2),
        grows(w.ls, w2.ls),
        sends_new(old, new, w, w2),
        w2.who.contains_key(c),
        !w.who.contains_key(c),
        0 <= i < w2.ls[w2.who[c]].acts.len(),
    ensures
        !(w2.ls[w2.who[c]].acts[i] is Sent),
{
    let j = w2.who[c];
    assert(begun_as(old, w2.ls[j]));
    if j < w.ls.len() {
        assert(ticks_ok(old.hist, w.ls[j]));
        assert(life_grows(w.ls[j], w2.ls[j]));
        assert(w2.ls[j].acts.take(w.ls[j].acts.len() as int)[0] == w.ls[j].acts[0]);
        assert(born(w.ls[j]) == old.hist.len());
    }
    if let Act::Sent { at, ps, .. } = w2.ls[j].acts[i] {
        let (d, m) = choose|d: ConnId, m: int| #[trigger] logged_since(old, new, d, m, at, ps) && w2.who.contains_key(d) && w2.who[d] == j;
        assert(d == c);
        assert(old.slots.dom().contains(c) && w.who.dom().contains(c));
    }
}

/// What a led life sent in the unit is of the draws its connection had.
#[verifier::spinoff_prover]
proof fn lemma_unit_frames(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId, i: int, k: int)
    requires
        unit_led(h, cfg, old, u, new, w, w2),
        w2.who.contains_key(c),
        w.who.contains_key(c),
        w.ls[w.who[c]].acts.len() <= i < w2.ls[w2.who[c]].acts.len(),
        w2.ls[w2.who[c]].acts[i] is Sent,
        0 <= k < w2.ls[w2.who[c]].acts[i]->Sent_ps.len(),
    ensures
        frames_drawn(draws_of(old.slots[c].q), w2.ls[w2.who[c]].acts[i]->Sent_ps[k].frames),
{
    reveal(unit_led);
    let j = w2.who[c];
    if let Act::Sent { at, ps, .. } = w2.ls[j].acts[i] {
        let (d, m) = choose|d: ConnId, m: int| #[trigger] logged_since(old, new, d, m, at, ps) && w2.who.contains_key(d) && w2.who[d] == j;
        assert(d == c);
        if let Unit::Transmit { slot, now } = u {
            lemma_sent_drawn(old, slot, now, new);
            assert(units_frame(old, new, Some(slot)));
            assert(slot == c);
            assert(packet_drawn(draws_of(old.slots[c].q), sent_log(new.slots[c].q)[m][k]));
        }
    }
}

/// A slot that was there.
#[verifier::spinoff_prover]
proof fn lemma_given_led(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, c: ConnId)
    requires
        unit_led(h, cfg, old, u, new, w, w2),
        all_given(h, cfg, old, w),
        w2.who.contains_key(c),
        w.who.contains_key(c),
    ensures
        given_by(h, cfg, w2.ls[w2.who[c]], draws_of(new.slots[c].q)),
{
    let j = w2.who[c];
    let (g, g2) = (draws_of(old.slots[c].q), draws_of(new.slots[c].q));
    assert(w.who[c] == j && 0 <= j < w.ls.len() && life_grows(w.ls[j], w2.ls[j])) by {
        reveal(unit_led);
    }
    assert(given_by(h, cfg, w.ls[j], g)) by {
        reveal(all_given);
    }
    assert(g.len() <= g2.len() && g2.no_duplicates() && forall|n: int| 0 <= n < g.len() ==> #[trigger] g2[n] == g[n]) by {
        reveal(unit_led);
        reveal(slot_after);
        assert(slot_after(h, w2.ls[w2.who[c]], new.slots[c].q));
        assert(w.who.dom().contains(c) && w2.who.dom().contains(c));
        assert(old.slots.contains_key(c) && new.slots.contains_key(c));
        let (e, off) = choose|e: Option<ConnId>, off: (spec_fn(int) -> int, (int, int))| #[trigger] unit_issued(old, new, e, off);
        reveal(issued_more);
    }
    assert forall|i: int, k: int| #![trigger w2.ls[j].acts[i]->Sent_ps[k]]
        w.ls[j].acts.len() <= i < w2.ls[j].acts.len() && w2.ls[j].acts[i] is Sent && 0 <= k < w2.ls[j].acts[i]->Sent_ps.len() implies frames_drawn(
        g,
        w2.ls[j].acts[i]->Sent_ps[k].frames,
    ) by {
        lemma_unit_frames(h, cfg, old, u, new, w, w2, c, i, k);
    }
    lemma_given_on(h, cfg, w.ls[j], w2.ls[j], g, g2);
}

/// A life no slot leads sent nothing in the unit.
#[verifier::spinoff_prover]
proof fn lemma_given_left(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World, j: int)
    requires
        unit_led(h, cfg, old, u, new, w, w2),
        all_given(h, cfg, old, w),
        0 <= j < w2.ls.len(),
        !led(w2, j),
    ensures
        has_given(h, cfg, w2.ls[j]),
{
    reveal(has_given);
    assert(j < w.ls.len() && life_grows(w.ls[j], w2.ls[j])) by {
        reveal(unit_led);
    }
    assert(has_given(h, cfg, w.ls[j])) by {
        reveal(all_given);
    }
    let g = choose|g: Seq<Seq<u8>>| #[trigger] given_by(h, cfg, w.ls[j], g);
    assert(g.no_duplicates()) by {
        reveal(given_by);
    }
    assert forall|i: int| w.ls[j].acts.len() <= i < w2.ls[j].acts.len() implies !(#[trigger] w2.ls[j].acts[i] is Sent) by {
        reveal(unit_led);
        if let Act::Sent { at, ps, .. } = w2.ls[j].acts[i] {
            let (d, m) = choose|d: ConnId, m: int| #[trigger] logged_since(old, new, d, m, at, ps) && w2.who.contains_key(d) && w2.who[d] == j;
            assert(led(w2, j));
        }
    }
    lemma_given_on(h, cfg, w.ls[j], w2.ls[j], g, g);
}

/// One unit keeps `all_given`.
#[verifier::spinoff_prover]
proof fn lemma_given_unit(h: Seq<Ev>, cfg: SpecConfig, old: SpecServer, u: Unit, new: SpecServer, w: World, w2: World)
    requires
        unit_led(h, cfg, old, u, new, w, w2),
        all_given(h, cfg, old, w),
    ensures
        all_given(h, cfg, new, w2),
{
    assert forall|c: ConnId| #[trigger] w2.who.contains_key(c) implies given_by(h, cfg, w2.ls[w2.who[c]], draws_of(new.slots[c].q)) by {
        if w.who.contains_key(c) {
            lemma_given_led(h, cfg, old, u, new, w, w2, c);
        } else {
            lemma_given_new(h, cfg, old, u, new, w, w2, c);
        }
    }
    assert forall|j: int| 0 <= j < w2.ls.len() implies has_given(h, cfg, #[trigger] w2.ls[j]) by {
        if led(w2, j) {
            reveal(has_given);
            let c = choose|c: ConnId| #[trigger] w2.who.contains_key(c) && w2.who[c] == j;
            assert(given_by(h, cfg, w2.ls[w2.who[c]], draws_of(new.slots[c].q)));
        } else {
            lemma_given_left(h, cfg, old, u, new, w, w2, j);
        }
    }
    reveal(all_given);
}

// =====================================================================================================================
// Over the run
// =====================================================================================================================

/// `slot_after` at a view.
#[verifier::spinoff_prover]
proof fn lemma_slot_after(h: Seq<Ev>, s: SpecServer, r: Led, b: int, c: ConnId)
    requires
        lives_at(s, b, r),
        s.hist.is_prefix_of(h),
        r.0.who.contains_key(c),
    ensures
        slot_after(h, r.0.ls[r.0.who[c]], s.slots[c].q),
{
    let (w, tk, q) = (r.0, r.2, s.slots[c].q);
    let j = w.who[c];
    assert(id_places_told(s, w, tk, b) && world_ok(s, w) && heard_ok(s, w));
    assert(slot_told(s.hist, s.cfg, w.ls[j], q)) by {
        reveal(heard_ok);
    }
    assert(conn_ids(s.hist, tk, j, draws_of(q)) && ids_differ(q));
    assert(w.ls[j].ids == given_of(tk, j));
    reveal(slot_after);
    if draws_of(q).len() > 0 {
        reveal(conn_ids);
        assert(issued(tk, j, 0));
        assert(w.ls[j].ids.dom().contains(0));
        lemma_made_later(s.hist, h, draws_of(q)[0], (tk.loc)(j, 0));
    }
}

/// A life the unit added is that of the slot it made.
#[verifier::spinoff_prover]
proof fn lemma_added_led(old: SpecServer, u: Unit, new: SpecServer, at: (int, int), r: Led)
    ensures
        forall|j: int| r.0.ls.len() <= j < led_next(old, u, new, at, r).0.ls.len() ==> #[trigger] led(led_next(old, u, new, at, r).0, j),
{
    reveal(led_next);
    reveal(acts_next);
    reveal(moved_next);
    let w2 = led_next(old, u, new, at, r).0;
    assert forall|j: int| r.0.ls.len() <= j < w2.ls.len() implies #[trigger] led(w2, j) by {
        let c = new_slot(old, new);
        assert(w2.who.contains_key(c) && w2.who[c] == j);
    }
}

/// `slot_after` of every slot of view `k`.
#[verifier::spinoff_prover]
proof fn lemma_slots_after(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        0 <= k <= units.len(),
        run[k].hist.is_prefix_of(h),
    ensures
        run[k].hist.len() > 0 && run[k].hist[0] is Start,
        forall|c: ConnId| #[trigger] led_of(run, units, k).0.who.contains_key(c) ==> slot_after(
            h,
            led_of(run, units, k).0.ls[led_of(run, units, k).0.who[c]],
            run[k].slots[c].q,
        ),
{
    hide(server_ok_run);
    let (r, b) = (led_of(run, units, k), drawn_to(run, units, k));
    lemma_wrote_upto(h, cfg, run, units, k);
    assert(lives_at(run[k], b, r)) by {
        reveal(led_at);
    }
    assert forall|c: ConnId| #[trigger] r.0.who.contains_key(c) implies slot_after(h, r.0.ls[r.0.who[c]], run[k].slots[c].q) by {
        lemma_slot_after(h, run[k], r, b, c);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_unit_led(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k < units.len(),
    ensures
        unit_led(h, cfg, run[k], units[k], run[k + 1], led_of(run, units, k).0, led_of(run, units, k + 1).0),
{
    hide(server_ok_run);
    let (old, u, new) = (run[k], units[k], run[k + 1]);
    let (r, r2) = (led_of(run, units, k), led_of(run, units, k + 1));
    let at = place_of(run, units, k);
    lemma_led_step(h, cfg, run, units, k);
    crate::compose::lemma_run_cfg(h, cfg, run, units, k);
    crate::taken::lemma_prefix(h, cfg, run, units, k + 1);
    lemma_added_led(old, u, new, at, r);
    assert(old.hist.is_prefix_of(h)) by {
        crate::taken::lemma_prefix(h, cfg, run, units, k);
    }
    lemma_slots_after(h, cfg, run, units, k);
    lemma_slots_after(h, cfg, run, units, k + 1);
    let x = lemma_unit_issued(old, u, new, at);
    reveal(unit_led);
}

/// At every view of a run.
#[verifier::spinoff_prover]
pub proof fn lemma_given_upto(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, k: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        0 <= k <= units.len(),
    ensures
        all_given(h, cfg, run[k], led_of(run, units, k).0),
    decreases k,
{
    hide(server_ok_run);
    if k == 0 {
        reveal(all_given);
    } else {
        lemma_given_upto(h, cfg, run, units, k - 1);
        lemma_unit_led(h, cfg, run, units, k - 1);
        lemma_given_unit(h, cfg, run[k - 1], units[k - 1], run[k], led_of(run, units, k - 1).0, led_of(run, units, k).0);
    }
}

/// `tokens_ok` and `ids_drawn_for`, of every life of the run.
#[verifier::spinoff_prover]
pub proof fn lemma_lift_given(h: Seq<Ev>, cfg: SpecConfig, run: Seq<SpecServer>, units: Seq<Unit>, ls: Seq<Life>, j: int)
    requires
        server_ok_run(h, cfg, run, units),
        run_ok(h, cfg, run, units),
        lives_are(run, units, ls),
        lives_told(h, cfg, ls),
        0 <= j < ls.len(),
    ensures
        tokens_ok(h, cfg, ls[j]),
        ids_drawn_for(h, ls[j]),
{
    hide(server_ok_run);
    lemma_given_upto(h, cfg, run, units, units.len() as int);
    assert(has_given(h, cfg, ls[j])) by {
        reveal(all_given);
        reveal(lives_are);
    }
    assert(all_fresh(h, cfg, ls[j]) && ids_placed(h, ls[j]));
    let one = seq![ls[j]];
    assert(ranges_apart(one)) by {
        assert forall|a: int, k: int, m: u64, n: u64| #![trigger one[a].ids.dom().contains(m), one[k].ids.dom().contains(n)]
            0 <= a < one.len() && 0 <= k < one.len() && one[a].ids.dom().contains(m) && one[k].ids.dom().contains(n) && (a != k || m != n)
                implies one[a].ids[m] != one[k].ids[n] by {
            assert(ls[j].ids.dom().contains(m) && ls[j].ids.dom().contains(n));
        }
    }
    lemma_tokens_ok(h, cfg, ls[j]);
    lemma_ids_drawn_for(h, cfg, ls[j]);
}

} // verus!
