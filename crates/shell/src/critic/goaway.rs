//! What the statement says of GOAWAY (docs/areas, mastercheck): RFC 9114 §5.2.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use h3::conn::spec_control::{ctrl_preamble, goaway_frames};
#[cfg(verus_keep_ghost)]
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;

verus! {

/// MM-29 (fixed): a GOAWAY names no request stream (RFC 9114 §7.2.6).
pub proof fn lemma_any_goaway_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, x: u64)
    requires
        l.out.contains_key(3),
        l.out[3] == ctrl_preamble() + goaway_frames(seq![x]),
        x <= h3::frame::VARINT_MAX,
        x % 4 != 0,
    ensures
        !goaways_ok(h, l),
        !life_ok(h, cfg, l),
{
    let gs = seq![x];
    assert(!goaways_ok(h, l)) by {
        assert(varints(gs));
        assert(l.out[3] == ctrl_preamble() + goaway_frames(gs) && gs[0] == x && (l.out.contains_key(0u64) || !l.out.contains_key(0u64)));
    }
}

/// MM-30 (fixed): a GOAWAY is sent that nobody asked for: the control stream goes on past its SETTINGS (§5.2).
pub proof fn lemma_goaway_serves_none_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, s: Seq<Fr>, k: PacketKind, pn: u64, to: Addr, offset: u64,
    data: Seq<u8>, fin: bool)
    requires
        offset + data.len() > ctrl_preamble().len(),
        last_tick(a) matches Some(t) ==> !stopped(h, t),
    ensures
        !frame_ok(h, cfg, l, a, s, k, pn, to, SpecFrame::Stream { stream_id: 3, offset, data, fin }),
{
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-5.2
//# This
//# identifier MAY be zero if no requests or pushes were processed.
/// MM-29, which was too strict: a server asked to stop sends a client that asked for nothing a GOAWAY of 0.
#[verifier::spinoff_prover]
pub proof fn lemma_goaway_zero_ok(h: Seq<Ev>, l: Life)
    requires
        l.out.contains_key(3) ==> l.out[3] == ctrl_preamble() + goaway_frames(seq![0u64]),
        forall|id: u64| id % 4 == 0 ==> !#[trigger] l.out.contains_key(id) && !read_before_stop(h, l.acts, id),
    ensures
        goaways_ok(h, l),
{
    hide(read_before_stop);
    if l.out.contains_key(3) {
        assert forall|gs: Seq<u64>, i: int, id: u64| #![trigger goaway_frames(gs), gs[i], l.out.contains_key(id)]
            l.out[3] == ctrl_preamble() + goaway_frames(gs) && varints(gs) && 0 <= i < gs.len() implies gs[i] % 4 == 0 && (id % 4 == 0
                && (l.out.contains_key(id) || read_before_stop(h, l.acts, id)) ==> id < gs[i]) by {
            lemma_zero_only(gs);
        }
    }
}

/// The GOAWAY of 0 is read as no other.
proof fn lemma_zero_only(gs: Seq<u64>)
    requires
        ctrl_preamble() + goaway_frames(seq![0u64]) == ctrl_preamble() + goaway_frames(gs),
        varints(gs),
    ensures
        gs == seq![0u64],
{
    let (a, p) = (seq![0u64], ctrl_preamble());
    assert((p + goaway_frames(gs)).skip(p.len() as int) =~= goaway_frames(gs));
    assert((p + goaway_frames(a)).skip(p.len() as int) =~= goaway_frames(a));
    crate::parted::lemma_same_goaways(a, gs);
}

/// And no other GOAWAY that turns away a request processed: one that was answered (`id`), or read before anyone asked the server to
/// stop. A GOAWAY of 0 turns away every request.
pub proof fn lemma_goaway_processed_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, x: u64, id: u64)
    requires
        l.out.contains_key(3),
        l.out[3] == ctrl_preamble() + goaway_frames(seq![x]),
        x <= h3::frame::VARINT_MAX,
        id % 4 == 0 && x <= id,
        l.out.contains_key(id) || read_before_stop(h, l.acts, id),
    ensures
        !goaways_ok(h, l),
        !life_ok(h, cfg, l),
{
    let gs = seq![x];
    assert(!goaways_ok(h, l)) by {
        assert(varints(gs));
        assert(l.out[3] == ctrl_preamble() + goaway_frames(gs) && gs[0] == x && (l.out.contains_key(id) || !l.out.contains_key(id)));
    }
}

/// Request `id` was answered, or read before the stop.
pub open spec fn processed(h: Seq<Ev>, l: Life, id: u64) -> bool {
    id % 4 == 0 && (l.out.contains_key(id) || read_before_stop(h, l.acts, id))
}

/// A GOAWAY of 0 is refused exactly when a request was answered, or read before the stop.
pub proof fn lemma_goaway_zero_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        l.out.contains_key(3),
        l.out[3] == ctrl_preamble() + goaway_frames(seq![0u64]),
    ensures
        !goaways_ok(h, l) <==> exists|id: u64| #[trigger] processed(h, l, id),
{
    if exists|id: u64| #[trigger] processed(h, l, id) {
        let id = choose|id: u64| #[trigger] processed(h, l, id);
        assert(0u64 <= h3::frame::VARINT_MAX) by (compute);
        lemma_goaway_processed_rejects(h, cfg, l, 0, id);
    } else {
        assert forall|id: u64| id % 4 == 0 implies !#[trigger] l.out.contains_key(id) && !read_before_stop(h, l.acts, id) by {
            assert(!processed(h, l, id));
        }
        lemma_goaway_zero_ok(h, l);
    }
}

/// `accounts_proved` refuses both.
pub proof fn lemma_goaway_not_past_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, x: u64, id: u64)
    requires
        0 <= j < ls.len(),
        ls[j].out.contains_key(3),
        ls[j].out[3] == ctrl_preamble() + goaway_frames(seq![x]),
        x <= h3::frame::VARINT_MAX,
        x % 4 != 0 || id % 4 == 0 && x <= id && (ls[j].out.contains_key(id) || read_before_stop(h, ls[j].acts, id)),
    ensures
        !accounts_proved(h, cfg, ls),
{
    let (l, gs) = (ls[j], seq![x]);
    assert(!goaways_ok(h, l)) by {
        assert(varints(gs));
        assert(l.out[3] == ctrl_preamble() + goaway_frames(gs) && gs[0] == x && (l.out.contains_key(id) || !l.out.contains_key(id)));
    }
}

/// A life that is `life_ok` has `goaways_ok`.
#[verifier::spinoff_prover]
pub proof fn lemma_life_goaways(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        life_ok(h, cfg, l),
    ensures
        goaways_ok(h, l),
{
    hide(act_ok);
}

//= https://www.rfc-editor.org/rfc/rfc9114#section-5.2
//# Requests or pushes with the indicated identifier or greater are
//# rejected (Section 4.1.1) by the sender of the GOAWAY.
/// MM-82 (fixed), which was too strict: the response to a request that crossed our GOAWAY was owed, though none may be sent. Its reset is
/// owed instead (`debt::lemma_owed_whatever_rejects` has the response).
pub proof fn lemma_rejected_is_owed_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, id: u64)
    requires
        crate::critic::debt::free(h, cfg, l, a),
        turned_away(h, l, a, id) && h3_read(a, id).0 > 0,
        id % 4 == 0 && !all_through(h, a, id),
        !(exists|n: nat| #[trigger] ended_at(frames_out(h, a), id, n)),
        !carried_by(h, a, |x: Fr| x.f matches SpecFrame::ResetStream { stream_id, .. } && stream_id == id),
        !clogged(h, l, a) && !all_busy(h, cfg, l, a),
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    crate::critic::debt::lemma_reset_owed(h, cfg, l, a, id, until);
    crate::critic::debt::lemma_debt(h, cfg, l, a, until, Duty::Reset(id));
}

} // verus!
