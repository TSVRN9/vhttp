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
        l.out[3] == ctrl_preamble() + goaway_frames(Seq::empty().push(x)),
        l.out.contains_key(0),
        x % 4 != 0 || x == 0,
    ensures
        !goaways_ok(h, l),
        !life_ok(h, cfg, l),
{
    let gs = Seq::<u64>::empty().push(x);
    assert(gs[0] == x);
    assert(!goaways_ok(h, l)) by {
        assert(l.out[3] == ctrl_preamble() + goaway_frames(gs) && 0 <= 0 < gs.len() && l.out.contains_key(0u64));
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
/// Open, for a ruling (cl-parts): `goaways_ok` is too strict. A server asked to stop sends a client that asked for nothing a GOAWAY of 0;
/// the bytes are also those of a number no varint holds, of which `goaways_ok` asks that it name a request stream. `goaways_past` allows it.
pub proof fn lemma_goaway_zero_refused(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        l.out.contains_key(3),
        l.out[3] == ctrl_preamble() + goaway_frames(seq![0u64]),
        forall|id: u64| id % 4 == 0 ==> !#[trigger] l.out.contains_key(id) && !read_before_stop(h, l.acts, id),
    ensures
        !goaways_ok(h, l),
        !life_ok(h, cfg, l),
        goaways_past(h, l),
{
    let v = (h3::frame::VARINT_MAX + 2) as u64;
    let (a, b) = (seq![0u64], seq![v]);
    h3::frame::lemma_varint_past_max(v);
    assert(goaway_frames(b) == goaway_frames(a)) by {
        reveal_with_fuel(goaway_frames, 2);
        assert(a.drop_last() =~= b.drop_last());
        assert(a.last() == 0 && b.last() == v);
    }
    assert(b[0] % 4 != 0);
    assert(!goaways_ok(h, l)) by {
        assert(l.out[3] == ctrl_preamble() + goaway_frames(b) && 0 <= 0 < b.len() && !l.out.contains_key(0u64));
    }
    assert forall|gs: Seq<u64>, i: int, id: u64| #![trigger goaway_frames(gs), gs[i], l.out.contains_key(id)]
        l.out[3] == ctrl_preamble() + goaway_frames(gs) && varints(gs) && 0 <= i < gs.len() implies gs[i] % 4 == 0 && (id % 4 == 0
            && (l.out.contains_key(id) || read_before_stop(h, l.acts, id)) ==> id < gs[i]) by {
        let p = ctrl_preamble();
        assert((p + goaway_frames(gs)).skip(p.len() as int) =~= goaway_frames(gs));
        assert((p + goaway_frames(a)).skip(p.len() as int) =~= goaway_frames(a));
        crate::parted::lemma_same_goaways(a, gs);
    }
}

/// `goaways_past` still refuses MM-29, a GOAWAY that names no request stream or one that was answered.
pub proof fn lemma_goaway_not_past_rejects(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, j: int, x: u64)
    requires
        0 <= j < ls.len(),
        ls[j].out.contains_key(3),
        ls[j].out[3] == ctrl_preamble() + goaway_frames(seq![x]),
        ls[j].out.contains_key(0),
        x <= h3::frame::VARINT_MAX,
        x % 4 != 0 || x == 0,
    ensures
        !accounts_proved(h, cfg, ls),
{
    let (l, gs) = (ls[j], seq![x]);
    assert(!goaways_past(h, l)) by {
        assert(varints(gs));
        assert(l.out[3] == ctrl_preamble() + goaway_frames(gs) && gs[0] == x && l.out.contains_key(0u64));
    }
}

/// `goaways_ok` has `goaways_past`.
pub proof fn lemma_goaways_past(h: Seq<Ev>, l: Life)
    requires
        goaways_ok(h, l),
    ensures
        goaways_past(h, l),
{
}

/// A life that is `life_ok` has `goaways_past`.
#[verifier::spinoff_prover]
pub proof fn lemma_life_goaways(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        life_ok(h, cfg, l),
    ensures
        goaways_past(h, l),
{
    hide(act_ok);
    assert(goaways_ok(h, l));
    lemma_goaways_past(h, l);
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
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    crate::critic::debt::lemma_reset_owed(h, cfg, l, a, id, until);
    crate::critic::debt::lemma_debt(h, cfg, l, a, until, Duty::Reset(id));
}

} // verus!
