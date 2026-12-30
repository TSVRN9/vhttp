//! How far the silences go that `master::debt` and `owes_reset` allow (`lapsed`, `id_draw_repeated`, `replied_first`): the history next to each
//! is still refused.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use crate::moves::{keeps, lives_asleep, owing, reads_at, rests, Told};
#[cfg(verus_keep_ghost)]
use crate::turn_lives::leads;
#[cfg(verus_keep_ghost)]
use crate::wake::timer_of;
#[cfg(verus_keep_ghost)]
use quic::route::ConnId;
#[cfg(verus_keep_ghost)]
use quic::api_spec::p10a::hs_deadline;
#[cfg(verus_keep_ghost)]
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;

verus! {

/// A connection before its deadlines, whose address has room for a datagram or which worked on, has not lapsed, whatever close it may make.
proof fn lemma_not_lapsed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        idle_at(h, cfg, l, a, false) matches Some(t) ==> time_of(h, a) < t,
        hs_complete(h, cfg, l, a) || time_of(h, a) < hs_deadline(time_of(h, a.take(1))),
        may_answer(h, cfg, l, a) || works_on(l.acts, a.len() as int),
    ensures
        !lapsed(h, cfg, l, a),
{
    reveal(lapsed);
}

/// The server goes quiet before the idle end, and HTTP/3 has no control stream of ours.
pub proof fn lemma_quiet_before_idle_end_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>)
    requires
        hs_complete(h, cfg, l, a),
        !answered(h, cfg, l, a, 3),
        !ending(h, cfg, l, a) && !no_path(h, cfg, l, a),
        idle_at(h, cfg, l, a, false) matches Some(t) ==> time_of(h, a) < t,
        may_answer(h, cfg, l, a),
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    lemma_not_lapsed(h, cfg, l, a);
    crate::critic::debt::lemma_control_debt(h, cfg, l, a, until);
    crate::critic::debt::lemma_debt(h, cfg, l, a, until, Duty::Control);
}

/// A reason to close that the server did not use is none to be silent: its address has no room for a datagram at this wait, and it opened a
/// packet or sent more than a close afterwards. Once "may close and cannot send" alone excused it.
pub proof fn lemma_goes_on_after_may_close_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>)
    requires
        hs_complete(h, cfg, l, a),
        !answered(h, cfg, l, a, 3),
        !ending(h, cfg, l, a) && !no_path(h, cfg, l, a),
        idle_at(h, cfg, l, a, false) matches Some(t) ==> time_of(h, a) < t,
        works_on(l.acts, a.len() as int),
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    lemma_not_lapsed(h, cfg, l, a);
    crate::critic::debt::lemma_control_debt(h, cfg, l, a, until);
    crate::critic::debt::lemma_debt(h, cfg, l, a, until, Duty::Control);
}

/// The same before the handshake's deadline: its probe timeout expired, and no probe goes.
pub proof fn lemma_quiet_before_handshake_deadline_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, until: Option<u64>)
    requires
        a.len() > 0,
        a.last() == (Act::Pto { k }),
        !discarded(h, cfg, l, a, k),
        may_answer(h, cfg, l, a) && !too_small(h, cfg, l, a, current_path(h, cfg, l, a)),
        !spent(h, cfg, l, a),
        !ending(h, cfg, l, a) && !no_path(h, cfg, l, a),
        idle_at(h, cfg, l, a, false) matches Some(t) ==> time_of(h, a) < t,
        !hs_complete(h, cfg, l, a) && time_of(h, a) < hs_deadline(time_of(h, a.take(1))),
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    lemma_not_lapsed(h, cfg, l, a);
    crate::critic::fixed::lemma_no_probe_rejects(h, cfg, l, a, k, until);
}

/// No turn drew since the client was last heard from, so no draw repeated an ID: the client's missing connection ID is owed.
pub proof fn lemma_no_draw_no_id_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>)
    requires
        crate::critic::debt::free(h, cfg, l, a),
        owes_id(h, cfg, l, a),
        last_heard(a) matches Some(at) ==> forall|q: int| tick_of(h, at) <= q < h.len() ==> !(#[trigger] h[q] is Rand),
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    assert(!id_draw_repeated(h, cfg, a)) by {
        reveal(id_draw_repeated);
    }
    crate::critic::debt::lemma_no_spare_id_rejects(h, cfg, l, a, until);
}

/// A wait the one connection's account refuses is refused among all of them too, where no turn since its client was last heard from drew
/// the first choice of a connection then alive.
pub proof fn lemma_unmatched_draw_asleep_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, l: Life, a: Seq<Act>, until: Option<u64>)
    requires
        !asleep_ok(h, cfg, l, a, until),
        !client_id_drawn(h, ls, a),
    ensures
        !asleep_ok_in(h, cfg, ls, l, a, until),
{
}

/// A server late after draws that matched nothing: none was repeated, and none was the first choice of a connection alive at it (a
/// connection gone does not count). The client's missing connection ID is owed.
pub proof fn lemma_unmatched_draw_no_id_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, l: Life, a: Seq<Act>, until: Option<u64>)
    requires
        crate::critic::debt::free(h, cfg, l, a),
        owes_id(h, cfg, l, a),
        !id_draw_repeated(h, cfg, a),
        last_heard(a) matches Some(at) ==> forall|q: int, c: int, p: Seq<u8>, j: int|
            #![trigger alive(h, ls, q).contains(j), cand(p, c)]
            tick_of(h, at) <= q < h.len() && h[q] is Rand && (p == crate::io::first_of(h[q]->Rand_bytes) || p == crate::io::second_of(
                h[q]->Rand_bytes,
            )) && 0 <= c < n_cands() && alive(h, ls, q).contains(j) ==> ls[j].odcid != cand(p, c),
    ensures
        !asleep_ok_in(h, cfg, ls, l, a, until),
{
    assert(!client_id_drawn(h, ls, a)) by {
        reveal(client_id_drawn);
    }
    crate::critic::debt::lemma_no_spare_id_rejects(h, cfg, l, a, until);
    lemma_unmatched_draw_asleep_rejects(h, cfg, ls, l, a, until);
}

/// `moves::lives_asleep` allows no more: a schedule where, at a clock read, a connection owes a duty that `may_leave` does not allow it to
/// leave and the server has not in hand (a new connection ID never is, RFC 9000 §5.1.1) is refused.
pub proof fn lemma_owed_not_left_rejects(t: Told, h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, c: ConnId, k: int, d: Duty)
    requires
        reads_at(t.r, k),
        leads(t.run, t.units, t.at[k], c, j),
        ({
            let (v, n) = (t.r.views[k], t.r.views[k].hist.len() as int);
            let a = until_tick(ls[j], n)->0;
            &&& owes(h.take(n), cfg, ls[j], a, timer_of(v, c), d)
            &&& !may_leave(h.take(n), ls, a, d)
            &&& !keeps(v, c, d)
        }),
    ensures
        !lives_asleep(t, h, cfg, ls),
{
    let (v, l) = (t.r.views[k], ls[j]);
    let n = v.hist.len() as int;
    assert(!asleep_ok_in(h.take(n), cfg, ls, l, until_tick(l, n)->0, timer_of(v, c)));
    assert(!rests(h, cfg, ls, l, v, c)) by {
        reveal(rests);
        assert(owing(h, cfg, l, n, timer_of(v, c), d)) by {
            reveal(owing);
        }
    }
    reveal(lives_asleep);
}

/// No response was written at all: a request in error is owed its reset (RFC 9114 §4.1 lets only a response sent before stand).
pub proof fn lemma_unanswered_error_unreset_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, id: u64)
    requires
        crate::critic::debt::free(h, cfg, l, a),
        id % 4 == 0 && stream_error(h, a, id),
        forall|i: int| 0 <= i < a.len() ==> #[trigger] a[i] != (Act::Reply { id }),
        !all_through(h, a, id) && !(exists|n: nat| #[trigger] ended_at(frames_out(h, a), id, n)),
        !carried_by(h, a, |x: Fr| x.f matches SpecFrame::ResetStream { stream_id, .. } && stream_id == id),
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    assert(!replied_first(h, a, id)) by {
        reveal(replied_first);
    }
    crate::critic::refusals::lemma_error_unreset_rejects(h, cfg, l, a, until, id);
}

} // verus!
