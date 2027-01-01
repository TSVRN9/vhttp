//! What a server owes, one duty at a time (docs/areas, mastercheck). `master::owes` is a `match` over all of them, dear to open in a module
//! that brings in more of the statement; so it is opened here alone, behind `owing`.
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;

#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;

verus! {

/// `owes`, opaque (`master::in_debt` is another thing: `debt` at a clock read).
#[verifier::opaque]
pub open spec fn owing(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, d: Duty) -> bool {
    owes(h, cfg, l, a, until, d)
}

pub proof fn lemma_debt(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, d: Duty)
    requires
        owing(h, cfg, l, a, until, d),
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    reveal(owing);
}

/// A connection whose end has begun owes a close in the spaces it did not close in, and to wake when the end is over: nothing more.
pub proof fn lemma_ending_owes(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, t: int, d: Duty)
    requires
        ending(h, cfg, l, a),
        end_at(h, cfg, l, a, true) == Some(t),
        0 <= t <= u64::MAX,
        // it closed in the one space whose keys there are
        close_in(a, PacketKind::Initial) && tls(h, cfg, l, a).1.len() == 0,
    ensures
        !owing(h, cfg, l, a, Some(t as u64), d),
{
    reveal(owing);
}

/// A reset the client is owed is a debt.
pub proof fn lemma_reset_owed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64, until: Option<u64>)
    requires
        free(h, cfg, l, a),
        owes_reset(h, cfg, l, a, id),
        stream_reset_due(h, a, id) || !clogged(h, l, a) && !all_busy(h, cfg, l, a),
    ensures
        owing(h, cfg, l, a, until, Duty::Reset(id)),
{
    lemma_free_owes(h, cfg, l, a, until, Duty::Reset(id));
}

#[verifier::spinoff_prover]
proof fn lemma_reply_due(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, id: u64)
    requires
        !ending(h, cfg, l, a) && !no_path(h, cfg, l, a) && !lapsed(h, cfg, l, a),
        reply_wanted(h, cfg, l, a, id),
    ensures
        debt(h, cfg, l, a, until, Duty::Reply(id)),
{
    hide(ending);
}

proof fn lemma_reply_able(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64)
    requires
        !ending(h, cfg, l, a) && !no_path(h, cfg, l, a) && !lapsed(h, cfg, l, a),
        owed_reply(h, cfg, a, id) is Some,
        !stream_stopped(h, a, id) && !reset_by(frames_in(h, a), id) && !answered(h, cfg, l, a, id) && !clogged(h, l, a),
        !over_their_limit(h, cfg, l, a, id) && !turned_away(h, l, a, id) && !turns_away(h, l, a, id) && !stream_error(h, a, id),
    ensures
        able(h, cfg, l, a, Duty::Reply(id)),
{
}

/// A response still to be written is a debt.
pub proof fn lemma_reply_debt(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, id: u64)
    requires
        !ending(h, cfg, l, a) && !no_path(h, cfg, l, a) && !lapsed(h, cfg, l, a),
        owed_reply(h, cfg, a, id) is Some,
        !stream_stopped(h, a, id) && !reset_by(frames_in(h, a), id) && !answered(h, cfg, l, a, id) && !clogged(h, l, a),
        !over_their_limit(h, cfg, l, a, id) && !turned_away(h, l, a, id) && !turns_away(h, l, a, id) && !stream_error(h, a, id),
    ensures
        owing(h, cfg, l, a, until, Duty::Reply(id)),
{
    lemma_reply_due(h, cfg, l, a, until, id);
    lemma_reply_able(h, cfg, l, a, id);
    reveal(owing);
}

/// So is a byte that came on a stream whose end was not read.
#[verifier::spinoff_prover]
pub proof fn lemma_read_debt(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, id: u64, n: nat)
    requires
        !ending(h, cfg, l, a) && !no_path(h, cfg, l, a) && !lapsed(h, cfg, l, a),
        id % 2 == 0 && !reset_by(frames_in(h, a), id) && !stopped_by(frames_out(h, a), id),
        !h3_read(a, id).1 && h3_read(a, id).0 <= n < bytes_in(frames_in(h, a), id).len(),
    ensures
        owing(h, cfg, l, a, until, Duty::Read(id, n)),
{
    hide(ending);
    reveal(owing);
}

/// Bytes that came on a stream not dropped, a critical one that was whole at its reset among them, are to be read.
#[verifier::spinoff_prover]
pub proof fn lemma_read_due(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, id: u64)
    requires
        !ending(h, cfg, l, a) && !no_path(h, cfg, l, a) && !lapsed(h, cfg, l, a),
        id % 2 == 0 && !dropped(frames_in(h, a), id) && !stopped_by(frames_out(h, a), id),
        !h3_read(a, id).1 && h3_read(a, id).0 < bytes_in(frames_in(h, a), id).len(),
    ensures
        owing(h, cfg, l, a, until, Duty::Read(id, h3_read(a, id).0)),
{
    hide(ending);
    reveal(owing);
}

/// So is its end.
#[verifier::spinoff_prover]
pub proof fn lemma_fin_due(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, id: u64)
    requires
        !ending(h, cfg, l, a) && !no_path(h, cfg, l, a) && !lapsed(h, cfg, l, a),
        id % 2 == 0 && !dropped(frames_in(h, a), id) && !stopped_by(frames_out(h, a), id),
        ended_at(frames_in(h, a), id, h3_read(a, id).0) && !h3_read(a, id).1,
    ensures
        owing(h, cfg, l, a, until, Duty::Fin(id)),
{
    hide(ending);
    reveal(owing);
}

proof fn lemma_control_due(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>)
    requires
        !ending(h, cfg, l, a) && !no_path(h, cfg, l, a) && !lapsed(h, cfg, l, a) && hs_complete(h, cfg, l, a),
        !answered(h, cfg, l, a, 3),
    ensures
        debt(h, cfg, l, a, until, Duty::Control),
{
    hide(tls);
}

proof fn lemma_control_able(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        hs_complete(h, cfg, l, a),
        !answered(h, cfg, l, a, 3),
        !ending(h, cfg, l, a) && !no_path(h, cfg, l, a) && !lapsed(h, cfg, l, a),
    ensures
        able(h, cfg, l, a, Duty::Control),
{
}

/// So is our control stream, once the handshake is complete.
pub proof fn lemma_control_debt(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>)
    requires
        hs_complete(h, cfg, l, a),
        !answered(h, cfg, l, a, 3),
        !ending(h, cfg, l, a) && !no_path(h, cfg, l, a) && !lapsed(h, cfg, l, a),
    ensures
        owing(h, cfg, l, a, until, Duty::Control),
{
    hide(ending);
    lemma_control_due(h, cfg, l, a, until);
    lemma_control_able(h, cfg, l, a);
    reveal(owing);
}

/// To wake by a time it must act at.
pub proof fn lemma_wake_debt(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, t: int)
    requires
        due_at(h, cfg, l, a, t),
        until matches Some(u) ==> u > t,
    ensures
        owing(h, cfg, l, a, until, Duty::Wake(t)),
{
    reveal(owing);
}

/// A close, in each space whose keys there are.
pub proof fn lemma_close_debt(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, k: PacketKind)
    requires
        !(end_at(h, cfg, l, a, false) matches Some(t) && t <= time_of(h, a)),
        must_close(h, cfg, l, a),
        !closed_by_them(h, a) && !spent(h, cfg, l, a),
        may_answer(h, cfg, l, a),
        !close_in(a, k) && keys_of(h, cfg, l, a, k, 0) is Some && !space_done(h, cfg, l, a, k),
        k is OneRtt ==> hs_complete(h, cfg, l, a) || tls_over(h, cfg, l, a),
        k is Handshake ==> hs_offered(h, cfg, l, a),
    ensures
        owing(h, cfg, l, a, until, Duty::Close(k)),
{
    hide(end_at);
    assert(able(h, cfg, l, a, Duty::Close(k)));
    assert(debt(h, cfg, l, a, until, Duty::Close(k)));
    lemma_owing(h, cfg, l, a, until, Duty::Close(k));
}

/// The two halves of `owing`, whatever they say.
pub proof fn lemma_owing(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, d: Duty)
    requires
        debt(h, cfg, l, a, until, d),
        able(h, cfg, l, a, d),
    ensures
        owing(h, cfg, l, a, until, d),
{
    // no `hide` here: with `debt` and `able` hidden this ran out at 12M, without it takes 2%
    reveal(owing);
}

#[verifier::spinoff_prover]
proof fn lemma_due_probe(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, k: PacketKind)
    requires
        !ending(h, cfg, l, a) && !no_path(h, cfg, l, a) && !lapsed(h, cfg, l, a),
        !discarded(h, cfg, l, a, k),
        owes_probe(a, k),
    ensures
        debt(h, cfg, l, a, until, Duty::Probe(k, ptos(a, k))),
{
    hide(tls::server::spec_on_crypto);
}

#[verifier::spinoff_prover]
proof fn lemma_probe_goes(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, n: nat)
    requires
        may_answer(h, cfg, l, a) && !too_small(h, cfg, l, a, current_path(h, cfg, l, a)) && !spent(h, cfg, l, a),
    ensures
        able(h, cfg, l, a, Duty::Probe(k, n)),
{
    hide(may_answer);
    hide(too_small);
}

/// A probe.
pub proof fn lemma_probe_debt(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, k: PacketKind)
    requires
        !ending(h, cfg, l, a) && !no_path(h, cfg, l, a) && !lapsed(h, cfg, l, a),
        may_answer(h, cfg, l, a) && !too_small(h, cfg, l, a, current_path(h, cfg, l, a)) && !spent(h, cfg, l, a),
        !discarded(h, cfg, l, a, k),
        owes_probe(a, k),
    ensures
        owing(h, cfg, l, a, until, Duty::Probe(k, ptos(a, k))),
{
    let d = Duty::Probe(k, ptos(a, k));
    lemma_due_probe(h, cfg, l, a, until, k);
    lemma_probe_goes(h, cfg, l, a, k, ptos(a, k));
    lemma_owing(h, cfg, l, a, until, d);
}

/// What the frames below share: the connection is up, and a full datagram may go to its path.
#[verifier::opaque]
pub open spec fn free(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    !ending(h, cfg, l, a) && !no_path(h, cfg, l, a) && !lapsed(h, cfg, l, a) && hs_complete(h, cfg, l, a) && may_go(h, cfg, l, a) && !spent(h, cfg, l, a)
}

pub proof fn lemma_free(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        !ending(h, cfg, l, a) && !no_path(h, cfg, l, a) && !lapsed(h, cfg, l, a) && hs_complete(h, cfg, l, a) && may_go(h, cfg, l, a) && !spent(h, cfg, l, a),
    ensures
        free(h, cfg, l, a),
{
    reveal(free);
}

/// What `d` asks beside `free`, for each debt the lemmas below name.
pub open spec fn frame_due(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, d: Duty) -> bool {
    match d {
        Duty::Reset(id) => owes_reset(h, cfg, l, a, id) && (stream_reset_due(h, a, id) || !clogged(h, l, a) && !all_busy(h, cfg, l, a)),
        Duty::Stop(id) => owes_stop(h, a, id),
        Duty::NewId(n) => owes_id(h, cfg, l, a) && n == seqs_issued(kept_out(h, a)).len() && !id_draw_repeated(h, cfg, a),
        Duty::Echo(n, x) => owes_echo(h, a, n, x) && may_reach(h, cfg, l, a, ev_peer(h[a[n]->Opened_at])),
        Duty::Challenge(y) => (owes_left(h, cfg, l, a, y) || y == current_path(h, cfg, l, a) && owes_wide(h, cfg, l, a, y)) && may_reach(h, cfg, l, a, y),
        Duty::StreamData(id, n) => owes_stream_data(h, cfg, a, id, n),
        Duty::Streams(n) => owes_streams(h, cfg, l, a, n),
        Duty::Retire(seq) => owes_retire(h, cfg, a, seq),
        Duty::Data(n) => owes_data(h, cfg, a, n),
        Duty::Done => owes_done(h, cfg, l, a),
        _ => false,
    }
}

/// Of `free`, what `debt` asks. The lemmas for each duty take this in place of `free`: one `reveal` more in them cost 10M.
pub proof fn lemma_free_up(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        free(h, cfg, l, a),
    ensures
        !ending(h, cfg, l, a) && !no_path(h, cfg, l, a) && !lapsed(h, cfg, l, a) && hs_complete(h, cfg, l, a),
{
    reveal(free);
}

// `free` and what is due make the debt: a lemma for each duty, as over any `d` the whole of `debt` unfolds.
proof fn lemma_due_reset(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, id: u64)
    requires
        !ending(h, cfg, l, a) && !no_path(h, cfg, l, a) && !lapsed(h, cfg, l, a) && hs_complete(h, cfg, l, a),
        owes_reset(h, cfg, l, a, id),
    ensures
        debt(h, cfg, l, a, until, Duty::Reset(id)),
{
    hide(tls);
}

proof fn lemma_due_stop(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, id: u64)
    requires
        !ending(h, cfg, l, a) && !no_path(h, cfg, l, a) && !lapsed(h, cfg, l, a) && hs_complete(h, cfg, l, a),
        owes_stop(h, a, id),
    ensures
        debt(h, cfg, l, a, until, Duty::Stop(id)),
{
    hide(tls);
}

proof fn lemma_due_id(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, n: nat)
    requires
        !ending(h, cfg, l, a) && !no_path(h, cfg, l, a) && !lapsed(h, cfg, l, a) && hs_complete(h, cfg, l, a),
        owes_id(h, cfg, l, a) && n == seqs_issued(kept_out(h, a)).len() && !id_draw_repeated(h, cfg, a),
    ensures
        debt(h, cfg, l, a, until, Duty::NewId(n)),
{
    hide(tls);
}

proof fn lemma_due_echo(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, n: int, x: Seq<u8>)
    requires
        !ending(h, cfg, l, a) && !no_path(h, cfg, l, a) && !lapsed(h, cfg, l, a) && hs_complete(h, cfg, l, a),
        owes_echo(h, a, n, x),
    ensures
        debt(h, cfg, l, a, until, Duty::Echo(n, x)),
{
    hide(tls);
}

proof fn lemma_due_left(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, y: Addr)
    requires
        !ending(h, cfg, l, a) && !no_path(h, cfg, l, a) && !lapsed(h, cfg, l, a) && hs_complete(h, cfg, l, a),
        owes_left(h, cfg, l, a, y),
    ensures
        debt(h, cfg, l, a, until, Duty::Challenge(y)),
{
    hide(tls);
}

proof fn lemma_due_wide(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, y: Addr)
    requires
        !ending(h, cfg, l, a) && !no_path(h, cfg, l, a) && !lapsed(h, cfg, l, a) && hs_complete(h, cfg, l, a),
        y == current_path(h, cfg, l, a) && owes_wide(h, cfg, l, a, y),
    ensures
        debt(h, cfg, l, a, until, Duty::Challenge(y)),
{
    hide(tls);
}

proof fn lemma_due_data(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, id: u64, n: u64)
    requires
        !ending(h, cfg, l, a) && !no_path(h, cfg, l, a) && !lapsed(h, cfg, l, a) && hs_complete(h, cfg, l, a),
        owes_stream_data(h, cfg, a, id, n),
    ensures
        debt(h, cfg, l, a, until, Duty::StreamData(id, n)),
{
    hide(tls);
}

proof fn lemma_due_streams(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, n: u64)
    requires
        !ending(h, cfg, l, a) && !no_path(h, cfg, l, a) && !lapsed(h, cfg, l, a) && hs_complete(h, cfg, l, a),
        owes_streams(h, cfg, l, a, n),
    ensures
        debt(h, cfg, l, a, until, Duty::Streams(n)),
{
    hide(tls);
}

proof fn lemma_due_retire(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, seq: u64)
    requires
        !ending(h, cfg, l, a) && !no_path(h, cfg, l, a) && !lapsed(h, cfg, l, a) && hs_complete(h, cfg, l, a),
        owes_retire(h, cfg, a, seq),
    ensures
        debt(h, cfg, l, a, until, Duty::Retire(seq)),
{
    hide(tls);
}

proof fn lemma_due_credit(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, n: u64)
    requires
        !ending(h, cfg, l, a) && !no_path(h, cfg, l, a) && !lapsed(h, cfg, l, a) && hs_complete(h, cfg, l, a),
        owes_data(h, cfg, a, n),
    ensures
        debt(h, cfg, l, a, until, Duty::Data(n)),
{
    hide(tls);
}

proof fn lemma_due_done(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>)
    requires
        !ending(h, cfg, l, a) && !no_path(h, cfg, l, a) && !lapsed(h, cfg, l, a) && hs_complete(h, cfg, l, a),
        owes_done(h, cfg, l, a),
    ensures
        debt(h, cfg, l, a, until, Duty::Done),
{
    hide(tls);
}

pub proof fn lemma_due_byte(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64, n: nat, until: Option<u64>)
    requires
        !ending(h, cfg, l, a) && !no_path(h, cfg, l, a) && !lapsed(h, cfg, l, a) && hs_complete(h, cfg, l, a),
        owes_stream(h, cfg, a, l, id, n),
    ensures
        debt(h, cfg, l, a, until, Duty::Stream(id, n)),
{
    hide(tls);
}

proof fn lemma_free_debt(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, d: Duty)
    requires
        free(h, cfg, l, a),
        frame_due(h, cfg, l, a, d),
    ensures
        debt(h, cfg, l, a, until, d),
{
    hide(debt);
    lemma_free_up(h, cfg, l, a);
    match d {
        Duty::Reset(id) => lemma_due_reset(h, cfg, l, a, until, id),
        Duty::Stop(id) => lemma_due_stop(h, cfg, l, a, until, id),
        Duty::NewId(n) => lemma_due_id(h, cfg, l, a, until, n),
        Duty::Echo(n, x) => lemma_due_echo(h, cfg, l, a, until, n, x),
        Duty::Challenge(y) => if owes_left(h, cfg, l, a, y) {
            lemma_due_left(h, cfg, l, a, until, y)
        } else {
            lemma_due_wide(h, cfg, l, a, until, y)
        },
        Duty::StreamData(id, n) => lemma_due_data(h, cfg, l, a, until, id, n),
        Duty::Streams(n) => lemma_due_streams(h, cfg, l, a, until, n),
        Duty::Retire(seq) => lemma_due_retire(h, cfg, l, a, until, seq),
        Duty::Data(n) => lemma_due_credit(h, cfg, l, a, until, n),
        Duty::Done => lemma_due_done(h, cfg, l, a, until),
        _ => {},
    }
}

pub proof fn lemma_free_go(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        free(h, cfg, l, a),
    ensures
        may_go(h, cfg, l, a),
{
    reveal(free);
}

#[verifier::spinoff_prover]
proof fn lemma_free_able(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, d: Duty)
    requires
        free(h, cfg, l, a),
        frame_due(h, cfg, l, a, d),
    ensures
        able(h, cfg, l, a, d),
{
    hide(tls::server::spec_on_crypto);
    lemma_free_go(h, cfg, l, a);
    assert(!spent(h, cfg, l, a)) by {
        reveal(free);
    }
}

pub proof fn lemma_free_owes(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, d: Duty)
    requires
        free(h, cfg, l, a),
        frame_due(h, cfg, l, a, d),
    ensures
        owing(h, cfg, l, a, until, d),
{
    lemma_free_debt(h, cfg, l, a, until, d);
    lemma_free_able(h, cfg, l, a, until, d);
    reveal(owing);
}

/// So is each of these, of what a lost packet carried or the client is out of.
pub proof fn lemma_stop_owing(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, id: u64)
    requires
        free(h, cfg, l, a),
        owes_stop(h, a, id),
    ensures
        owing(h, cfg, l, a, until, Duty::Stop(id)),
{
    lemma_free_owes(h, cfg, l, a, until, Duty::Stop(id));
}

pub proof fn lemma_retire_owing(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, seq: u64)
    requires
        free(h, cfg, l, a),
        owes_retire(h, cfg, a, seq),
    ensures
        owing(h, cfg, l, a, until, Duty::Retire(seq)),
{
    lemma_free_owes(h, cfg, l, a, until, Duty::Retire(seq));
}

pub proof fn lemma_credit_owing(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, n: u64)
    requires
        free(h, cfg, l, a),
        owes_data(h, cfg, a, n),
    ensures
        owing(h, cfg, l, a, until, Duty::Data(n)),
{
    lemma_free_owes(h, cfg, l, a, until, Duty::Data(n));
}

pub proof fn lemma_window_owing(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, id: u64, n: u64)
    requires
        free(h, cfg, l, a),
        owes_stream_data(h, cfg, a, id, n),
    ensures
        owing(h, cfg, l, a, until, Duty::StreamData(id, n)),
{
    lemma_free_owes(h, cfg, l, a, until, Duty::StreamData(id, n));
}

pub proof fn lemma_streams_owing(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, n: u64)
    requires
        free(h, cfg, l, a),
        owes_streams(h, cfg, l, a, n),
    ensures
        owing(h, cfg, l, a, until, Duty::Streams(n)),
{
    lemma_free_owes(h, cfg, l, a, until, Duty::Streams(n));
}

pub proof fn lemma_done_owing(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>)
    requires
        free(h, cfg, l, a),
        owes_done(h, cfg, l, a),
    ensures
        owing(h, cfg, l, a, until, Duty::Done),
{
    hide(owes_done);
    lemma_free_owes(h, cfg, l, a, until, Duty::Done);
}

/// The answer to a challenge is a debt, where it may go.
pub proof fn lemma_echo_owed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, x: Seq<u8>, until: Option<u64>)
    requires
        free(h, cfg, l, a),
        owes_echo(h, a, n, x),
        may_reach(h, cfg, l, a, ev_peer(h[a[n]->Opened_at])),
    ensures
        owing(h, cfg, l, a, until, Duty::Echo(n, x)),
{
    lemma_free_owes(h, cfg, l, a, until, Duty::Echo(n, x));
}

/// MM-60 (fixed), which was too strict: where the client left no ID to send with, it is none.
pub proof fn lemma_echo_not_owed(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int, x: Seq<u8>, until: Option<u64>)
    requires
        forall|c: Seq<u8>| !#[trigger] cid_for(h, a, c, ev_peer(h[a[n]->Opened_at])),
    ensures
        !owing(h, cfg, l, a, until, Duty::Echo(n, x)),
{
    reveal(owing);
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-5.1.1
//# An endpoint SHOULD ensure that its peer has a sufficient number of
//# available and unused connection IDs.
/// MM-79 (fixed): a server gives its client one connection ID and no more.
pub proof fn lemma_no_spare_id_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>)
    requires
        free(h, cfg, l, a),
        owes_id(h, cfg, l, a),
        // MM-id-draw: no draw since it was last heard from repeated an ID
        !id_draw_repeated(h, cfg, a),
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    let d = Duty::NewId(seqs_issued(kept_out(h, a)).len());
    lemma_free_owes(h, cfg, l, a, until, d);
    lemma_debt(h, cfg, l, a, until, d);
}

/// MM-114 (fixed): in place of the connection ID its client lacks, a server sends one it gave before, again and again. Each such
/// frame made the duty a new one, so `moves` never counted; now it stays what it was.
pub proof fn lemma_same_id_again_rejects(h: Seq<Ev>, a: Seq<Act>, x: Act)
    requires
        x is Sent && x->Sent_ps.len() == 1 && x->Sent_ps[0].frames.len() == 1,
        x->Sent_ps[0].frames[0] matches SpecFrame::NewConnectionId { seq, .. } && seqs_issued(kept_out(h, a)).contains(seq),
        kept_out(h, a.push(x)) == kept_out(h, a) + frames_of(ev_now(h[x->Sent_at]), ev_peer(h[x->Sent_at]), x->Sent_ps),
    ensures
        seqs_issued(kept_out(h, a.push(x))).len() == seqs_issued(kept_out(h, a)).len(),
{
    let p = x->Sent_ps[0];
    let (now, to) = (ev_now(h[x->Sent_at]), ev_peer(h[x->Sent_at]));
    let g = frames_of(now, to, x->Sent_ps);
    reveal_with_fuel(frames_of, 2);
    assert(x->Sent_ps.drop_last().len() == 0);
    assert(g =~= seq![Fr { k: p.kind, pn: p.pn, now, peer: to, f: p.frames[0] }]);
    let k = kept_out(h, a) + g;
    assert(k.drop_last() =~= kept_out(h, a) && k.last() == g[0]);
    assert(seqs_issued(k) =~= seqs_issued(kept_out(h, a)));
}

/// Credit a stream of the client's waits for is a debt.
proof fn lemma_credit_debt(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, id: u64, n: u64)
    requires
        free(h, cfg, l, a),
        owes_stream_data(h, cfg, a, id, n),
    ensures
        owing(h, cfg, l, a, until, Duty::StreamData(id, n)),
{
    lemma_free_owes(h, cfg, l, a, until, Duty::StreamData(id, n));
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-4.2
//# Therefore, a receiver MUST NOT wait for a
//# STREAM_DATA_BLOCKED or DATA_BLOCKED frame before sending a
//# MAX_STREAM_DATA or MAX_DATA frame; doing so could result in the
//# sender being blocked for the rest of the connection.
/// MM-71 (fixed): the client's control stream or a QPACK stream `id` filled its window, and the server sleeps.
pub proof fn lemma_uni_credit_never_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, id: u64)
    requires
        free(h, cfg, l, a),
        id % 4 == 2 && high(frames_in(h, a), id) > 0,
        bytes_in(frames_in(h, a), id).len() >= max_stream_data(kept_out(h, a), id, cfg.params@.initial_max_stream_data_uni),
        !(exists|m: nat| #[trigger] final_size(frames_in(h, a), id, m)),
        !stopped_by(kept_out(h, a), id),
        max_stream_data(kept_out(h, a), id, cfg.params@.initial_max_stream_data_uni) < h3::frame::VARINT_MAX,
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    let n = max_stream_data(kept_out(h, a), id, cfg.params@.initial_max_stream_data_uni);
    assert(id % 2 == 0 && id % 4 != 0);
    assert(owes_stream_data(h, cfg, a, id, n));
    lemma_credit_debt(h, cfg, l, a, until, id, n);
    lemma_debt(h, cfg, l, a, until, Duty::StreamData(id, n));
}

/// MM-113 (fixed): the client used up its request streams and waits for more, all over but one, `x`, whose request takes long. A server
/// that gives none before that one is over too could sleep.
pub proof fn lemma_one_stream_holds_all_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, n: u64, x: int)
    requires
        free(h, cfg, l, a),
        cfg.params@.initial_max_streams_bidi >= 100,
        n == max_streams(kept_out(h, a), true, cfg.params@.initial_max_streams_bidi) && 0 < n < pow2(60),
        opened_up_to(frames_in(h, a), (4 * (n - 1)) as u64),
        forall|k: int| 0 <= k < n && k != x ==> #[trigger] stream_over(h, cfg, l, a, (4 * k) as u64),
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    let open = vstd::set_lib::set_int_range(0, n as int).filter(|k: int| !stream_over(h, cfg, l, a, (4 * k) as u64));
    vstd::set_lib::lemma_int_range(0, n as int);
    assert(open.subset_of(set![x]));
    vstd::set_lib::lemma_len_subset(open, set![x]);
    assert(owes_streams(h, cfg, l, a, n));
    lemma_free_owes(h, cfg, l, a, until, Duty::Streams(n));
    lemma_debt(h, cfg, l, a, until, Duty::Streams(n));
}

/// And MM-113's other half, which was too strict: our response is sent and not yet acknowledged, so the stream is not over (RFC 9000 §3.1:
/// "Data Sent"), and counted as over.
pub proof fn lemma_unacked_stream_not_over(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64)
    requires
        forall|n: nat| #[trigger] ended_at(frames_out(h, a), id, n) ==> !byte_reached(h, a, id, n),
        !reset_by(frames_out(h, a), id),
    ensures
        !stream_over(h, cfg, l, a, id),
{
    let f = |x: Fr| x.f matches SpecFrame::ResetStream { stream_id, .. } && stream_id == id;
    assert(!reached_them(h, a, f));
}

/// Also too strict: a stream all of whose response was acknowledged, which we then reset, was over though the reset was still on its way
/// (RFC 9000 §3.1: "Reset Sent").
pub proof fn lemma_cut_on_way_over_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64)
    requires
        reset_by(frames_out(h, a), id),
        !reached_them(h, a, |x: Fr| x.f matches SpecFrame::ResetStream { stream_id, .. } && stream_id == id),
    ensures
        !stream_over(h, cfg, l, a, id),
{
}

/// MM-73, MM-82 (fixed), which were too strict: a response the client's SETTINGS do not allow, or to a request a GOAWAY of ours turned
/// away, is owed no more.
pub proof fn lemma_owed_whatever_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, id: u64)
    requires
        over_their_limit(h, cfg, l, a, id) || turned_away(h, l, a, id),
    ensures
        !owing(h, cfg, l, a, until, Duty::Reply(id)),
{
    reveal(owing);
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-13.3
//# *  Cancellation of stream transmission, as carried in a RESET_STREAM
//# frame, is sent until acknowledged or until all stream data is
//# acknowledged by the peer (that is, either the "Reset Recvd" or
//# "Data Recvd" state is reached on the sending part of the stream).
/// MM-87 (fixed): the server resets request `id` for a reason of its own, every packet with the reset is lost, and it sleeps.
pub proof fn lemma_lost_reset_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, id: u64)
    requires
        free(h, cfg, l, a),
        id % 4 == 0 && reset_by(frames_out(h, a), id) && !all_through(h, a, id),
        !carried_by(h, a, |x: Fr| x.f matches SpecFrame::ResetStream { stream_id, .. } && stream_id == id),
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    lemma_reset_owed(h, cfg, l, a, id, until);
    lemma_debt(h, cfg, l, a, until, Duty::Reset(id));
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-13.3
//# *  Similarly, a request to cancel stream transmission, as encoded in
//# a STOP_SENDING frame, is sent until the receiving part of the
//# stream enters either a "Data Recvd" or "Reset Recvd" state; see
//# Section 3.5.
/// MM-87 (fixed), the other half: so is a STOP_SENDING.
pub proof fn lemma_lost_stop_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, id: u64)
    requires
        free(h, cfg, l, a),
        owes_stop(h, a, id),
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    lemma_free_owes(h, cfg, l, a, until, Duty::Stop(id));
    lemma_debt(h, cfg, l, a, until, Duty::Stop(id));
}

/// MM-88 (fixed), which was too strict: a packet with our HANDSHAKE_DONE was declared lost, and then the client acknowledged it. The
/// frame is owed no more (RFC 9000 §13.3, quoted at `missing`); so for every frame `carried_by` is asked about.
pub proof fn lemma_acknowledged_owed_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, n: int)
    requires
        0 <= n < frames_out(h, a).len() && frames_out(h, a)[n].f is HandshakeDone,
        ack_got(h, a, frames_out(h, a)[n].k, frames_out(h, a)[n].pn),
    ensures
        !owing(h, cfg, l, a, until, Duty::Done),
{
    reveal(owing);
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.3.3
//# In response to an apparent migration, endpoints MUST validate the
//# previously active path using a PATH_CHALLENGE frame.
/// MM-90 (fixed): act `m` took the connection from `y` to elsewhere while no validation of `y` was underway, and the server sleeps though
/// it has sent `y` no challenge since and waits for no answer from there. (An attacker who sends the client's packets on from elsewhere,
/// first, had the connection.) A challenge sent long before the leave, its time over, does not count as one underway.
#[verifier::spinoff_prover]
pub proof fn lemma_left_path_unasked_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, m: int, y: Addr)
    requires
        free(h, cfg, l, a),
        left_by(h, cfg, l, a, m, y),
        current_path(h, cfg, l, a) != y,
        may_reach(h, cfg, l, a, y),
        !challenge_out(h, cfg, l, a, y),
        !underway(h, cfg, l, a.take(m + 1), a, y),
        forall|n: int, b: bool| m < n < a.len() ==> !#[trigger] challenged(h, a, n, y, b),
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    assert(owes_left(h, cfg, l, a, y));
    lemma_free_owes(h, cfg, l, a, until, Duty::Challenge(y));
    lemma_debt(h, cfg, l, a, until, Duty::Challenge(y));
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.4
//# Path validation only fails when the endpoint attempting to validate
//# the path abandons its attempt to validate the path.
/// MM-90 as first stated asked too much: every act that took the connection from `y` found a validation of `y` underway, so
/// no challenge is owed to `y` for having been left, though that one's time is over by now or its packet was lost.
pub proof fn lemma_left_outlived_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Addr)
    requires
        forall|m: int| #[trigger] left_by(h, cfg, l, a, m, y) ==> underway(h, cfg, l, a.take(m + 1), a, y),
    ensures
        !owes_left(h, cfg, l, a, y),
{
}

/// Not excused: a challenge with no answer, `x` having answered a later one before it was left. That validation ended; nothing is
/// underway, and `lemma_left_path_unasked_rejects` asks for a new one.
pub proof fn lemma_answered_since_underway_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr, all: Seq<Act>)
    requires
        forall|n: int| 0 <= n < a.len() && #[trigger] challenged(h, a, n, x, false) ==> exists|k: int| n < k < a.len() && #[trigger] challenged(h, a, k, x, true),
    ensures
        !underway(h, cfg, l, a, all, x),
{
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-13.3
//# A liveness or path validation check using PATH_CHALLENGE frames is
//# sent periodically until a matching PATH_RESPONSE frame is received
//# or until there is no remaining need for liveness or path
//# validation checking.
/// Not excused: a challenge whose own packet was declared lost, whatever else of its datagram was not.
pub proof fn lemma_lost_challenge_underway_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Addr, all: Seq<Act>)
    requires
        forall|n: int| 0 <= n < a.len() && #[trigger] challenged(h, a, n, x, false) ==> !asked_still(h, a, all, n, x),
    ensures
        !underway(h, cfg, l, a, all, x),
{
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-8.2.1
//# To ensure that the path MTU is large enough, the endpoint
//# MUST perform a second path validation by sending a PATH_CHALLENGE
//# frame in a datagram of at least 1200 bytes.
/// MM-194 (fixed): the client's new address `y` was validated by a challenge in a short datagram, act `n`, for its first packets from there were small. More came
/// from there, act `i`, and the server sleeps without the second validation, on a path that may not take 1200 bytes.
pub proof fn lemma_short_validation_enough_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, n: int, i: int, y: Addr)
    requires
        free(h, cfg, l, a),
        current_path(h, cfg, l, a) == y && may_reach(h, cfg, l, a, y),
        0 <= n < i < a.len() && challenged(h, a, n, y, true) && came_after(h, a, n, i, y),
        forall|m: int, b: bool| 0 <= m < a.len() && #[trigger] challenged(h, a, m, y, b) ==> ev_data(h[a[m]->Sent_at]).len() < quic::codes::MIN_INITIAL_DATAGRAM,
        !challenge_out(h, cfg, l, a, y),
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    assert(owes_wide(h, cfg, l, a, y)) by { reveal(owes_wide); }
    lemma_free_owes(h, cfg, l, a, until, Duty::Challenge(y));
    lemma_debt(h, cfg, l, a, until, Duty::Challenge(y));
}

/// Not asked for: a third. One challenge in a datagram of 1200 bytes went to `y`, answered or not, and what comes of it is that validation's.
pub proof fn lemma_wide_again_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, y: Addr, m: int, b: bool)
    requires
        0 <= m < a.len() && challenged(h, a, m, y, b),
        ev_data(h[a[m]->Sent_at]).len() >= quic::codes::MIN_INITIAL_DATAGRAM,
    ensures
        !owes_wide(h, cfg, l, a, y),
{
    reveal(owes_wide);
}

//= https://www.rfc-editor.org/rfc/rfc9001#section-6.6
//# If the total number of received packets that fail
//# authentication within the connection, across all keys, exceeds the
//# integrity limit for the selected AEAD, the endpoint MUST immediately
//# close the connection with a connection error of type
//# AEAD_LIMIT_REACHED and not process any more packets.
/// OPEN (row audit-forgeries): more packets came for the connection than it opened, by more than the integrity limit, and nothing else is wrong. The statement
/// lets the server close then (`may_close`), and asks for no close: it may go on for good.
pub proof fn lemma_forgeries_without_end(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, k: PacketKind)
    requires
        packets_for(h, l, turn_end(h, a)) > quic::api_spec::p4d::integ_limit() + packets_opened(a),
        !must_close(h, cfg, l, a),
    ensures
        may_close(h, cfg, l, a, false, quic::codes::AEAD_LIMIT_REACHED),
        !owes(h, cfg, l, a, until, Duty::Close(k)),
{
}

/// `critic::lemma_open_findings` for the forgeries (row audit-forgeries).
pub proof fn lemma_forgeries_finding(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, k: PacketKind) {
    if packets_for(h, l, turn_end(h, a)) > quic::api_spec::p4d::integ_limit() + packets_opened(a) && !must_close(h, cfg, l, a) {
        lemma_forgeries_without_end(h, cfg, l, a, until, k);
    }
}

} // verus!
