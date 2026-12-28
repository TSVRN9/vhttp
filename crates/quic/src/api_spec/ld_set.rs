//! RFC 9000 §13.3: what a connection counts as sent (`out`) is in a 1-RTT packet in flight, or in one detected whose report waits, or was
//! acknowledged; and what it counts as acknowledged (`got`) was (`set_held`). A step that reports nothing keeps it; a report of a lost
//! packet takes what it carried out of `out`, and one of an acknowledged packet may put it in `got`; a packet sent may put it in `out`.
use vstd::prelude::*;

use super::ld_held::*;
#[cfg(verus_keep_ghost)]
use super::ld_heard::did_one;
use super::ld_run::*;
#[cfg(verus_keep_ghost)]
use super::ld_sent::{carries, elic, flying, in_flight, sent_more};
#[cfg(verus_keep_ghost)]
use crate::api::recovery::{pump_report, rec_inv};
use crate::api_spec::conn_api::SpecRecord;
use crate::datagram::{PathId, SpecOutPacket};
use crate::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use crate::frame::spec_frame_type;
#[cfg(verus_keep_ghost)]
use crate::payload::ack_eliciting;
use crate::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use crate::payload::frames_sendable;
#[cfg(verus_keep_ghost)]
use crate::rec_frames::{desc_spec, descs};
use crate::sent::RecFrame;

verus! {

/// No packet below 1-RTT carries it.
pub open spec fn app(q: Claim) -> bool {
    !(q is Crypto) && !(q matches Claim::Is(f) && f is Crypto)
}

#[verifier::opaque]
pub open spec fn set_held(r: LdRun, out: spec_fn(Claim) -> bool, got: spec_fn(Claim) -> bool) -> bool {
    &&& r.now_state().v.space_gen[2] == 0 ==> forall|q: Claim| #[trigger] out(q) ==> carry(r.now_state(), q) || acked_once(r, r.steps.len() as int, q)
    &&& forall|q: Claim| #[trigger] got(q) ==> acked_once(r, r.steps.len() as int, q)
    &&& forall|q: Claim| #[trigger] out(q) ==> app(q)
    &&& forall|q: Claim| #[trigger] got(q) ==> app(q)
}

/// Nothing counts as sent.
pub proof fn lemma_set_none(r: LdRun, out: spec_fn(Claim) -> bool, got: spec_fn(Claim) -> bool)
    requires
        forall|q: Claim| !(#[trigger] out(q)),
        forall|q: Claim| !(#[trigger] got(q)),
    ensures
        set_held(r, out, got),
{
    reveal(set_held);
}

/// The history went on with no report, and nothing more counts as sent.
#[verifier::spinoff_prover]
pub proof fn lemma_set_on(o: LdRun, n: LdRun, out: spec_fn(Claim) -> bool, got: spec_fn(Claim) -> bool, out2: spec_fn(Claim) -> bool, got2: spec_fn(Claim) -> bool)
    requires
        ld_ok(o),
        set_held(o, out, got),
        n.grew(o),
        ok_kept(o, n),
        forall|i: int| o.steps.len() <= i < n.steps.len() ==> !((#[trigger] n.steps[i]).act is Pump),
        forall|q: Claim| #[trigger] out2(q) ==> out(q),
        forall|q: Claim| #[trigger] got2(q) ==> got(q),
    ensures
        set_held(n, out2, got2),
{
    reveal(set_held);
    let (i, m) = (o.steps.len() as int, n.steps.len() as int);
    assert(i <= m) by {
        reveal(LdRun::grew);
    }
    lemma_run_at(o, n, i);
    if n.now_state().v.space_gen[2] == 0 {
        lemma_gen_back(n, i, m);
    }
    assert forall|q: Claim| #[trigger] got2(q) implies acked_once(n, m, q) by {
        assert(got(q));
        lemma_acked_more(o, n, q);
    }
    assert forall|q: Claim| #[trigger] out2(q) && n.now_state().v.space_gen[2] == 0 implies carry(n.now_state(), q) || acked_once(n, m, q) by {
        assert(out(q));
        if carry(o.now_state(), q) {
            lemma_carry_on(n, i, m, q);
        } else {
            lemma_acked_more(o, n, q);
        }
    }
}

/// No step: what counts as acknowledged may count as sent.
pub proof fn lemma_set_idle(o: LdRun, out: spec_fn(Claim) -> bool, got: spec_fn(Claim) -> bool, out2: spec_fn(Claim) -> bool, got2: spec_fn(Claim) -> bool)
    requires
        set_held(o, out, got),
        forall|q: Claim| #[trigger] out2(q) ==> out(q) || got(q),
        forall|q: Claim| #[trigger] got2(q) ==> got(q),
    ensures
        set_held(o, out2, got2),
{
    reveal(set_held);
}

/// What counts as sent, and as acknowledged, after the report `p`: `q` of `out` and `got` before.
pub open spec fn out_after(p: Option<(bool, SpecRecord)>, out: bool, q: Claim) -> bool {
    match p {
        Some((true, r)) => out && !bears(r.frames, q),
        Some((false, r)) => out || bears(r.frames, q),
        None => out,
    }
}

pub open spec fn got_after(p: Option<(bool, SpecRecord)>, got: bool, q: Claim) -> bool {
    got || (p matches Some((lost, r)) && !lost && bears(r.frames, q))
}

/// No record below 1-RTT holds a claim of 1-RTT.
proof fn lemma_low_has(r: SpecRecord, q: Claim)
    requires
        low_ok(r),
        app(q),
    ensures
        !bears(r.frames, q),
{
    if let Claim::Is(f) = q {
        if r.frames.contains(f) {
            let i = choose|i: int| 0 <= i < r.frames.len() && r.frames[i] == f;
            assert(r.frames[i] is Crypto);
        }
    }
}

/// A report.
#[verifier::spinoff_prover]
pub proof fn lemma_set_pump(o: LdRun, n: LdRun, act: LdAct, out: spec_fn(Claim) -> bool, got: spec_fn(Claim) -> bool, out2: spec_fn(Claim) -> bool, got2: spec_fn(Claim) -> bool)
    requires
        ld_ok(o),
        low(o.now_state()),
        set_held(o, out, got),
        did_one(o, n, act),
        act is Pump,
        forall|q: Claim| #[trigger] out2(q) ==> app(q) && (out_after(pump_report(o.now_state().v), out(q), q) || got(q)),
        forall|q: Claim| #[trigger] got2(q) ==> app(q) && got_after(pump_report(o.now_state().v), got(q), q),
    ensures
        set_held(n, out2, got2),
{
    let m = o.steps.len() as int;
    let p = pump_report(o.now_state().v);
    assert(n.grew(o)) by {
        reveal(LdRun::grew);
        assert(n.steps.subrange(0, m) =~= o.steps);
    }
    lemma_run_at(o, n, m);
    super::ld_thm::lemma_at(n, m);
    lemma_at_shape(n, m);
    reveal(set_held);
    assert forall|q: Claim| app(q) && (p matches Some((lost, r)) && !lost && bears(r.frames, q)) implies #[trigger] acked_once(n, m + 1, q) by {
        lemma_report_once(o, q);
        lemma_acked_more(o, n, q);
    }
    assert forall|q: Claim| #[trigger] got2(q) implies acked_once(n, m + 1, q) by {
        if got(q) {
            lemma_acked_more(o, n, q);
        }
    }
    if n.now_state().v.space_gen[2] == 0 {
        lemma_gen_back(n, m, m + 1);
        assert forall|q: Claim| #[trigger] out2(q) implies carry(n.now_state(), q) || acked_once(n, m + 1, q) by {
            if out(q) || got(q) {
                if acked_once(o, m, q) {
                    lemma_acked_more(o, n, q);
                } else if !carry(n.now_state(), q) {
                    lemma_carry_pump(n.at(m), act, n.at(m + 1), q);
                }
            }
        }
    }
}

/// What a packet reported as acknowledged carried was acknowledged.
proof fn lemma_report_once(o: LdRun, q: Claim)
    requires
        ld_ok(o),
        low(o.now_state()),
        app(q),
        pump_report(o.now_state().v) matches Some((lost, r)) && !lost && bears(r.frames, q),
    ensures
        acked_once(o, o.steps.len() as int, q),
{
    let m = o.steps.len() as int;
    lemma_at_shape(o, m);
    let b = o.now_state().v.backlog[0];
    assert(b.next < b.records.len());
    if b.space != 2 {
        reveal(low);
        assert(low_ok(b.records[b.next as int]));
        lemma_low_has(b.records[b.next as int], q);
    }
    lemma_backlog_acked(o, m, 0, b.next as int, q);
}

/// Each ID of `w`, whose RETIRE_CONNECTION_ID waits for its acknowledgment (`PeerCids::retire_unacked_spec`), is in a 1-RTT packet in
/// flight, or in one detected whose report waits (RFC 9000 §5.1.2). `set_held` would let it go with any packet acknowledged: an ID
/// retired with its path may have had one while a second is on its way.
#[verifier::opaque]
pub open spec fn waits_held(r: LdRun, w: Seq<u64>) -> bool {
    r.now_state().v.space_gen[2] == 0 ==> forall|s: u64| #[trigger] w.contains(s) ==> carry(r.now_state(), Claim::Is(RecFrame::RetireConnectionId(s)))
}

/// What it says of one of them.
pub proof fn lemma_waits_one(r: LdRun, w: Seq<u64>, s: u64)
    requires
        waits_held(r, w),
        r.now_state().v.space_gen[2] == 0,
        w.contains(s),
    ensures
        carry(r.now_state(), Claim::Is(RecFrame::RetireConnectionId(s))),
{
    reveal(waits_held);
}

pub proof fn lemma_waits_none(r: LdRun, w: Seq<u64>)
    requires
        w.len() == 0,
    ensures
        waits_held(r, w),
{
    reveal(waits_held);
}

/// The history went on with no report, and none more waits.
#[verifier::spinoff_prover]
pub proof fn lemma_waits_on(o: LdRun, n: LdRun, w: Seq<u64>, w2: Seq<u64>)
    requires
        ld_ok(o),
        waits_held(o, w),
        n.grew(o),
        ok_kept(o, n),
        forall|i: int| o.steps.len() <= i < n.steps.len() ==> !((#[trigger] n.steps[i]).act is Pump),
        forall|s: u64| #[trigger] w2.contains(s) ==> w.contains(s),
    ensures
        waits_held(n, w2),
{
    reveal(waits_held);
    let (i, m) = (o.steps.len() as int, n.steps.len() as int);
    assert(i <= m) by {
        reveal(LdRun::grew);
    }
    lemma_run_at(o, n, i);
    if n.now_state().v.space_gen[2] == 0 {
        lemma_gen_back(n, i, m);
        assert forall|s: u64| #[trigger] w2.contains(s) implies carry(n.now_state(), Claim::Is(RecFrame::RetireConnectionId(s))) by {
            assert(w.contains(s));
            lemma_carry_on(n, i, m, Claim::Is(RecFrame::RetireConnectionId(s)));
        }
    }
}

/// A report: those it took wait no more.
#[verifier::spinoff_prover]
pub proof fn lemma_waits_pump(o: LdRun, n: LdRun, act: LdAct, w: Seq<u64>, w2: Seq<u64>)
    requires
        ld_ok(o),
        waits_held(o, w),
        did_one(o, n, act),
        act is Pump,
        forall|s: u64| #[trigger] w2.contains(s) ==> w.contains(s) && !(pump_report(o.now_state().v) matches Some((_, r)) && bears(r.frames,
            Claim::Is(RecFrame::RetireConnectionId(s)))),
    ensures
        waits_held(n, w2),
{
    let m = o.steps.len() as int;
    assert(n.grew(o)) by {
        reveal(LdRun::grew);
        assert(n.steps.subrange(0, m) =~= o.steps);
    }
    lemma_run_at(o, n, m);
    super::ld_thm::lemma_at(n, m);
    lemma_at_shape(n, m);
    reveal(waits_held);
    if n.now_state().v.space_gen[2] == 0 {
        lemma_gen_back(n, m, m + 1);
        assert forall|s: u64| #[trigger] w2.contains(s) implies carry(n.now_state(), Claim::Is(RecFrame::RetireConnectionId(s))) by {
            let q = Claim::Is(RecFrame::RetireConnectionId(s));
            assert(w.contains(s));
            if !carry(n.now_state(), q) {
                lemma_carry_pump(n.at(m), act, n.at(m + 1), q);
            }
        }
    }
}

/// The packets `ps` sent from `o` to `n`, by no report: what they carry may wait.
#[verifier::spinoff_prover]
pub proof fn lemma_waits_sent(o: LdRun, n: LdRun, ps: Seq<SpecOutPacket>, d: PathId, t: u64, w: Seq<u64>, w2: Seq<u64>)
    requires
        ld_ok(o),
        ld_mute(o, n),
        sent_more(sents(o.steps), sents(n.steps), ps, d, t),
        forall|i: int| 0 <= i < ps.len() ==> frames_sendable((#[trigger] ps[i]).frames, ps[i].kind),
        waits_held(o, w),
        forall|s: u64| #[trigger] w2.contains(s) ==> w.contains(s) || packs(ps, Claim::Is(RecFrame::RetireConnectionId(s))),
    ensures
        waits_held(n, w2),
{
    assert(n.grew(o) && ok_kept(o, n) && forall|i: int| o.steps.len() <= i < n.steps.len() ==> mute_act((#[trigger] n.steps[i]).act)) by {
        reveal(ld_dry);
        reveal(ld_unloaded);
    }
    let w1 = w.filter(|s: u64| w2.contains(s));
    assert forall|s: u64| #[trigger] w1.contains(s) implies w.contains(s) by {
        w.lemma_filter_contains_rev(|s: u64| w2.contains(s), s);
    }
    lemma_waits_on(o, n, w, w1);
    reveal(waits_held);
    if n.now_state().v.space_gen[2] == 0 {
        assert forall|s: u64| #[trigger] w2.contains(s) implies carry(n.now_state(), Claim::Is(RecFrame::RetireConnectionId(s))) by {
            if w.contains(s) {
                let i = choose|i: int| 0 <= i < w.len() && w[i] == s;
                w.lemma_filter_contains(|s: u64| w2.contains(s), i);
                assert(w1.contains(s));
            } else {
                lemma_packed_carry(o, n, ps, d, t, Claim::Is(RecFrame::RetireConnectionId(s)));
            }
        }
    }
}

/// What it refuses: an ID that waits and is in no packet without a report.
pub proof fn lemma_unwaited_rejects(r: LdRun, w: Seq<u64>, s: u64)
    requires
        r.now_state().v.space_gen[2] == 0,
        w.contains(s),
        !carry(r.now_state(), Claim::Is(RecFrame::RetireConnectionId(s))),
    ensures
        !waits_held(r, w),
{
    reveal(waits_held);
}

/// The packets `ps` hold it.
pub open spec fn packs(ps: Seq<SpecOutPacket>, q: Claim) -> bool {
    exists|i: int| 0 <= i < ps.len() && bears(descs((#[trigger] ps[i]).frames), q)
}

pub(super) proof fn lemma_descs_eliciting(fs: Seq<SpecFrame>) -> (i: int)
    requires
        descs(fs).len() > 0,
    ensures
        0 <= i < fs.len(),
        ack_eliciting(spec_frame_type(fs[i])),
    decreases fs.len(),
{
    let f = fs[fs.len() - 1];
    if desc_spec(f) is Some {
        assert(ack_eliciting(spec_frame_type(f))) by {
            if let SpecFrame::Stream { offset, fin, .. } = f {
                let (x, y) = (if offset > 0 { 4u64 } else { 0 }, if fin { 1u64 } else { 0 });
                assert(8 <= (8u64 | x | 2 | y) < 16) by (bit_vector)
                    requires
                        x == 0 || x == 4,
                        y == 0 || y == 1,
                ;
                assert(spec_frame_type(f) == (8u64 | x | 2 | y));
            }
        }
        fs.len() - 1
    } else {
        let i = lemma_descs_eliciting(fs.drop_last());
        assert(fs[i] == fs.drop_last()[i]);
        i
    }
}

/// The packets `ps` sent from `o` to `n`, by no report: what they carry may count as sent.
#[verifier::spinoff_prover]
pub proof fn lemma_set_sent(o: LdRun, n: LdRun, ps: Seq<SpecOutPacket>, d: PathId, t: u64, out: spec_fn(Claim) -> bool, got: spec_fn(Claim) -> bool,
    out2: spec_fn(Claim) -> bool, got2: spec_fn(Claim) -> bool)
    requires
        ld_ok(o),
        ld_mute(o, n),
        sent_more(sents(o.steps), sents(n.steps), ps, d, t),
        forall|i: int| 0 <= i < ps.len() ==> frames_sendable((#[trigger] ps[i]).frames, ps[i].kind),
        set_held(o, out, got),
        forall|q: Claim| #[trigger] out2(q) ==> out(q) || app(q) && packs(ps, q),
        forall|q: Claim| #[trigger] got2(q) ==> got(q),
    ensures
        set_held(n, out2, got2),
{
    let (i0, m) = (o.steps.len() as int, n.steps.len() as int);
    assert(n.grew(o) && ok_kept(o, n) && forall|i: int| i0 <= i < m ==> mute_act((#[trigger] n.steps[i]).act)) by {
        reveal(ld_dry);
        reveal(ld_unloaded);
    }
    let out1 = |q: Claim| out(q) && out2(q);
    lemma_set_on(o, n, out, got, out1, got2);
    reveal(set_held);
    if n.now_state().v.space_gen[2] == 0 {
        assert forall|q: Claim| #[trigger] out2(q) implies carry(n.now_state(), q) || acked_once(n, m, q) by {
            if out(q) {
                assert(out1(q));
            } else {
                lemma_packed_carry(o, n, ps, d, t, q);
            }
        }
    }
}

#[verifier::spinoff_prover]
pub(super) proof fn lemma_packed_carry(o: LdRun, n: LdRun, ps: Seq<SpecOutPacket>, d: PathId, t: u64, q: Claim)
    requires
        ld_ok(o),
        ld_mute(o, n),
        sent_more(sents(o.steps), sents(n.steps), ps, d, t),
        forall|i: int| 0 <= i < ps.len() ==> frames_sendable((#[trigger] ps[i]).frames, ps[i].kind),
        app(q),
        packs(ps, q),
        n.now_state().v.space_gen[2] == 0,
    ensures
        carry(n.now_state(), q),
{
    let (i0, m) = (o.steps.len() as int, n.steps.len() as int);
    let (a, b) = (sents(o.steps), sents(n.steps));
    assert(n.grew(o) && ok_kept(o, n) && forall|i: int| i0 <= i < m ==> mute_act((#[trigger] n.steps[i]).act)) by {
        reveal(ld_dry);
        reveal(ld_unloaded);
    }
    assert(n.steps.take(i0) =~= o.steps && i0 <= m) by {
        reveal(LdRun::grew);
        assert(n.steps.take(i0) =~= n.steps.subrange(0, i0));
    }
    assert(n.steps.take(m) =~= n.steps);
    let i = choose|i: int| 0 <= i < ps.len() && bears(descs((#[trigger] ps[i]).frames), q);
    let p = ps[i];
    if !(p.kind is OneRtt) {
        lemma_low_descs(p.frames, p.kind);
        if let Claim::Is(f) = q {
            let z = choose|z: int| 0 <= z < descs(p.frames).len() && descs(p.frames)[z] == f;
            assert(descs(p.frames)[z] is Crypto);
        }
        assert(false);
    }
    assert(descs(p.frames).len() > 0);
    let e = lemma_descs_eliciting(p.frames);
    assert(elic(p));
    let y = lemma_flying_has(ps, i);
    let x = a.len() + y;
    assert(b.len() == a.len() + flying(ps).len() && carries(b[x], flying(ps)[y], d, t)) by {
        reveal(sent_more);
        assert(b[a.len() + y] == b[x]);
    }
    let t0 = lemma_sent_when(n, m, i0, x);
    lemma_gen_back(n, t0 + 1, m);
    lemma_at_shape(n, t0);
    super::ld_thm::lemma_at(n, t0);
    lemma_carry_sent(n.at(t0), n.steps[t0].act, n.at(t0 + 1), q);
    lemma_carry_on(n, t0 + 1, m, q);
}

/// The same, of a stretch that sent nothing.
pub proof fn lemma_set_unsent(o: LdRun, n: LdRun, out: spec_fn(Claim) -> bool, got: spec_fn(Claim) -> bool, out2: spec_fn(Claim) -> bool, got2: spec_fn(Claim) -> bool)
    requires
        ld_ok(o),
        ld_mute(o, n),
        set_held(o, out, got),
        forall|q: Claim| #[trigger] out2(q) ==> out(q),
        forall|q: Claim| #[trigger] got2(q) ==> got(q),
    ensures
        set_held(n, out2, got2),
{
    reveal(ld_dry);
    reveal(ld_unloaded);
    lemma_set_on(o, n, out, got, out2, got2);
}

/// What it refuses: something that counts as sent, though no packet in flight and none detected carries it and none that did was acknowledged.
pub proof fn lemma_unset_rejects(r: LdRun, out: spec_fn(Claim) -> bool, got: spec_fn(Claim) -> bool, q: Claim)
    requires
        r.now_state().v.space_gen[2] == 0,
        out(q),
        !carry(r.now_state(), q),
        !acked_once(r, r.steps.len() as int, q),
    ensures
        !set_held(r, out, got),
{
    reveal(set_held);
}

} // verus!
