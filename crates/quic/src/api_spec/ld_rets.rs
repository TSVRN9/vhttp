//! RFC 9000 §5.1.2, §13.3: each RETIRE_CONNECTION_ID of ours that is neither owed nor acknowledged is in a 1-RTT packet in flight, or in
//! one detected whose report waits (`rets_flying`). So those not acknowledged are on their way, and a new one may wait for them.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use super::conn_marks::{peer_marks, retire_out};
use super::ld_held::*;
#[cfg(verus_keep_ghost)]
use super::ld_heard::did_one;
use super::ld_run::*;
#[cfg(verus_keep_ghost)]
use super::ld_sent::sent_more;
use super::ld_set::*;
#[cfg(verus_keep_ghost)]
use crate::api::recovery::pump_report;
use crate::api_spec::conn_api::SpecRecord;
use crate::cid::{LocalCids, PeerCids};
#[cfg(verus_keep_ghost)]
use crate::conn::{ids_report, peer_ids_left, rec_retires, rets_kept};
use crate::datagram::{PathId, SpecOutPacket};
#[cfg(verus_keep_ghost)]
use crate::payload::frames_sendable;
use crate::sent::RecFrame;

verus! {

pub open spec fn ret_claim(s: u64) -> Claim {
    Claim::Is(RecFrame::RetireConnectionId(s))
}

/// Our RETIRE_CONNECTION_ID for `s` went, and is not acknowledged.
pub open spec fn unacked_ret(p: PeerCids, s: u64) -> bool {
    retire_out(p, s) && !p.acked().contains(s)
}

#[verifier::opaque]
pub open spec fn rets_flying(r: LdRun, p: PeerCids) -> bool {
    r.now_state().v.space_gen[2] == 0 ==> forall|s: u64| #[trigger] unacked_ret(p, s) ==> carry(r.now_state(), ret_claim(s))
}

/// The client told us to retire none.
pub proof fn lemma_rets_none(r: LdRun, p: PeerCids)
    requires
        p.largest_rpt_spec() == 0,
    ensures
        rets_flying(r, p),
{
    reveal(rets_flying);
}

/// The history went on with no report, and none more went.
#[verifier::spinoff_prover]
pub proof fn lemma_rets_on(o: LdRun, n: LdRun, p: PeerCids, p2: PeerCids)
    requires
        ld_ok(o),
        rets_flying(o, p),
        n.grew(o),
        ok_kept(o, n),
        forall|i: int| o.steps.len() <= i < n.steps.len() ==> !((#[trigger] n.steps[i]).act is Pump),
        peer_marks(p, p2),
    ensures
        rets_flying(n, p2),
{
    reveal(rets_flying);
    let (i, m) = (o.steps.len() as int, n.steps.len() as int);
    assert(i <= m) by {
        reveal(LdRun::grew);
    }
    lemma_run_at(o, n, i);
    if n.now_state().v.space_gen[2] == 0 {
        lemma_gen_back(n, i, m);
        assert forall|s: u64| #[trigger] unacked_ret(p2, s) implies carry(n.now_state(), ret_claim(s)) by {
            assert(unacked_ret(p, s));
            lemma_carry_on(n, i, m, ret_claim(s));
        }
    }
}

/// The same, of a stretch that sent nothing.
pub proof fn lemma_rets_unsent(o: LdRun, n: LdRun, p: PeerCids, p2: PeerCids)
    requires
        ld_ok(o),
        ld_mute(o, n),
        rets_flying(o, p),
        peer_marks(p, p2),
    ensures
        rets_flying(n, p2),
{
    reveal(ld_dry);
    reveal(ld_unloaded);
    lemma_rets_on(o, n, p, p2);
}

/// The packets `ps` sent from `o` to `n`, by no report: a retirement that went is in one of them.
#[verifier::spinoff_prover]
pub proof fn lemma_rets_sent(o: LdRun, n: LdRun, ps: Seq<SpecOutPacket>, d: PathId, t: u64, p: PeerCids, p2: PeerCids)
    requires
        ld_ok(o),
        ld_mute(o, n),
        sent_more(sents(o.steps), sents(n.steps), ps, d, t),
        forall|i: int| 0 <= i < ps.len() ==> frames_sendable((#[trigger] ps[i]).frames, ps[i].kind),
        rets_flying(o, p),
        forall|s: u64| #[trigger] retire_out(p2, s) ==> retire_out(p, s) || packs(ps, ret_claim(s)),
        p2.acked() == p.acked(),
    ensures
        rets_flying(n, p2),
{
    lemma_rets_unsent(o, n, p, p);
    reveal(rets_flying);
    if n.now_state().v.space_gen[2] == 0 {
        assert forall|s: u64| #[trigger] unacked_ret(p2, s) implies carry(n.now_state(), ret_claim(s)) by {
            if retire_out(p, s) {
                assert(unacked_ret(p, s));
            } else {
                lemma_packed_carry(o, n, ps, d, t, ret_claim(s));
            }
        }
    }
}

/// A report: what the lost packet carried is owed again, and what the acknowledged one did is acknowledged.
#[verifier::spinoff_prover]
pub proof fn lemma_rets_pump(o: LdRun, n: LdRun, act: LdAct, p: PeerCids, l: LocalCids, p2: PeerCids, l2: LocalCids)
    requires
        ld_ok(o),
        did_one(o, n, act),
        act is Pump,
        p.wf(),
        peer_ids_left(p, p2),
        rets_kept(p, p2),
        ids_report(p, l, pump_report(o.now_state().v), p2, l2),
        rets_flying(o, p),
    ensures
        rets_flying(n, p2),
{
    let m = o.steps.len() as int;
    let r = pump_report(o.now_state().v);
    assert(n.grew(o)) by {
        reveal(LdRun::grew);
        assert(n.steps.subrange(0, m) =~= o.steps);
    }
    lemma_run_at(o, n, m);
    super::ld_thm::lemma_at(n, m);
    lemma_at_shape(n, m);
    reveal(rets_flying);
    if n.now_state().v.space_gen[2] == 0 {
        lemma_gen_back(n, m, m + 1);
        assert forall|s: u64| #[trigger] unacked_ret(p2, s) implies carry(n.now_state(), ret_claim(s)) by {
            lemma_rets_reported(p, l, r, p2, l2, s);
            if !carry(n.now_state(), ret_claim(s)) {
                lemma_carry_pump(n.at(m), act, n.at(m + 1), ret_claim(s));
            }
        }
    }
}

/// None reported: as it was.
pub proof fn lemma_rets_idle(o: LdRun, p: PeerCids, l: LocalCids, p2: PeerCids, l2: LocalCids)
    requires
        rets_flying(o, p),
        p.wf(),
        peer_ids_left(p, p2),
        rets_kept(p, p2),
        ids_report(p, l, None, p2, l2),
    ensures
        rets_flying(o, p2),
{
    reveal(rets_flying);
    if o.now_state().v.space_gen[2] == 0 {
        assert forall|s: u64| #[trigger] unacked_ret(p2, s) implies carry(o.now_state(), ret_claim(s)) by {
            lemma_rets_reported(p, l, None, p2, l2, s);
        }
    }
}

/// One not acknowledged after the report was not before, and the report is of no packet that carried it.
proof fn lemma_rets_reported(p: PeerCids, l: LocalCids, r: Option<(bool, SpecRecord)>, p2: PeerCids, l2: LocalCids, s: u64)
    requires
        p.wf(),
        peer_ids_left(p, p2),
        rets_kept(p, p2),
        ids_report(p, l, r, p2, l2),
        unacked_ret(p2, s),
    ensures
        unacked_ret(p, s),
        r matches Some((_, rec)) ==> !bears(rec.frames, ret_claim(s)),
{
    p.lemma_wf();
    reveal(ids_report);
    if p.retire_pending_spec().contains(s) {
        assert(p2.retire_pending_spec().contains(s));
    }
    if p.acked().contains(s) {
        assert(p2.acked().contains(s));
    }
    assert(p.retired(s));
    if let Some((lost, rec)) = r {
        super::conn_marks::lemma_rec_retires(rec.frames, s);
        if rec_retires(rec.frames, s) {
            assert(p.retire_unacked_spec().contains(s));
        }
    }
}

/// Those not acknowledged, one by one: each is in a packet that recovery holds.
pub proof fn lemma_unacked_flying(r: LdRun, p: PeerCids)
    requires
        rets_flying(r, p),
        p.wf(),
        r.now_state().v.space_gen[2] == 0,
    ensures
        p.retire_unacked_spec().no_duplicates(),
        forall|i: int| 0 <= i < p.retire_unacked_spec().len() ==> (#[trigger] p.retire_unacked_spec()[i]) < p.largest_rpt_spec() && carry(
            r.now_state(),
            ret_claim(p.retire_unacked_spec()[i]),
        ),
{
    reveal(rets_flying);
    p.lemma_unacked();
    let u = p.retire_unacked_spec();
    assert forall|i: int| 0 <= i < u.len() implies (#[trigger] u[i]) < p.largest_rpt_spec() && carry(r.now_state(), ret_claim(u[i])) by {
        assert(unacked_ret(p, u[i]));
    }
}

/// What it refuses: a retirement that counts as sent and not acknowledged, though no packet in flight and none detected carries it.
pub proof fn lemma_rets_lost_rejects(r: LdRun, p: PeerCids, s: u64)
    requires
        r.now_state().v.space_gen[2] == 0,
        unacked_ret(p, s),
        !carry(r.now_state(), ret_claim(s)),
    ensures
        !rets_flying(r, p),
{
    reveal(rets_flying);
}

} // verus!
