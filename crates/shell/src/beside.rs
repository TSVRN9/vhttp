//! The narrowed reading of D1 ruled for the plain lives (docs/areas/cl-echofull.md). The plain lives have no act of
//! loss recovery, so they cannot show that a HANDSHAKE_DONE was declared lost. For that one ground, a close with INTERNAL_ERROR over a full
//! table with the HANDSHAKE_DONE lost, the whole life's acts at the same point may stand for the plain ones (`closes_beside`). Every other
//! close still needs its ground on the plain acts. `story::accounted_by` says this of the plain lives (`accounts_beside`); the owner approved
//! exactly this on 2026-12-30, and nothing wider.
use vstd::prelude::*;

use crate::master::*;
use crate::strip::strip;
use crate::theorem::*;
use quic::api::recovery::MAX_RECORDS;
use quic::codes::INTERNAL_ERROR;
use quic::datagram::SpecOutPacket;
use quic::frame::SpecFrame;

verus! {

/// `full_at` by the HANDSHAKE_DONE alone.
pub open spec fn done_at(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, n: int) -> bool {
    &&& 0 <= n <= a.len()
    &&& tracked(h, cfg, l, a.take(n)) >= MAX_RECORDS
    &&& done_dropped(h, cfg, l, a.take(n))
    &&& forall|i: int| n <= i < a.len() ==> ((#[trigger] a[i]) matches Act::Sent { ps, .. } ==> only_closes(ps))
}

/// Act `t` of `m` is act `i` of `l`, the two lists before them one but for loss recovery's acts, and `m`'s acts until then give the ground.
pub open spec fn done_beside(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, i: int, t: int) -> bool {
    &&& 0 <= t < m.acts.len()
    &&& m.acts[t] == l.acts[i]
    &&& strip(m.acts.take(t)) == strip(l.acts.take(i))
    &&& exists|n: int| #[trigger] done_at(h, cfg, m, m.acts.take(t), n)
}

/// `dgram_closes` of act `i` of `l`, with that one ground taken from `m` too.
pub open spec fn dgram_beside(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, i: int, ps: Seq<SpecOutPacket>) -> bool {
    forall|j: int, x: int| 0 <= j < ps.len() && 0 <= x < ps[j].frames.len() ==> (#[trigger] ps[j].frames[x] matches SpecFrame::ConnectionClose {
        app,
        error_code,
        frame_type,
        reason,
    } ==> frame_type == 0 && reason.len() == 0 && (close_known(h, cfg, l, l.acts.take(i), ps[j].kind, app, error_code) || !app && error_code
        == INTERNAL_ERROR && exists|t: int| #[trigger] done_beside(h, cfg, l, m, i, t)))
}

/// `closes_known` of the life `l`, `m` being `l` with loss recovery's acts.
pub open spec fn closes_beside(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life) -> bool {
    forall|i: int| 0 <= i < l.acts.len() ==> ((#[trigger] l.acts[i]) matches Act::Sent { ps, .. } ==> dgram_beside(h, cfg, l, m, i, ps))
}

/// `accounts_proved` of the plain lives `ls`, whose whole lives are `ms`: word for word but for `closes_beside` and
/// `acts_reset_beside`.
pub open spec fn accounts_beside(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>) -> bool {
    &&& accounts_woven(h, cfg, ls)
    &&& forall|j: int| 0 <= j < ls.len() ==> closes_beside(h, cfg, #[trigger] ls[j], ms[j]) && errors_end(h, cfg, ls[j]) && dgrams_sealed(h, cfg, ls[j])
    &&& forall|j: int| 0 <= j < ls.len() ==> tokens_ok(h, cfg, #[trigger] ls[j]) && ids_drawn_for(h, ls[j])
    &&& forall|j: int| 0 <= j < ls.len() ==> goaways_ok(h, #[trigger] ls[j])
    &&& forall|j: int| 0 <= j < ls.len() ==> crate::rested::acts_rested(h, #[trigger] ls[j])
    &&& forall|j: int| 0 <= j < ls.len() ==> crate::client_reset::acts_reset_beside(h, cfg, #[trigger] ls[j], ms[j])
    &&& forall|j: int| 0 <= j < ls.len() ==> gone_known(h, cfg, #[trigger] ls[j])
    &&& forall|j: int| 0 <= j < ls.len() ==> crate::spent::dgrams_unspent(h, cfg, #[trigger] ls[j])
    &&& forall|j: int| 0 <= j < ls.len() ==> dgrams_spun(#[trigger] ls[j])
    &&& forall|j: int| 0 <= j < ls.len() ==> resets_unreplied(#[trigger] ls[j])
    &&& forall|j: int| 0 <= j < ls.len() ==> stays_home(h, #[trigger] ls[j])
    &&& forall|j: int| 0 <= j < ls.len() ==> closes_first(h, cfg, #[trigger] ls[j]) && closes_timely(h, cfg, ls[j]) && theirs_last(h, cfg, ls[j]) && resets_last(ls[j])
    &&& forall|j: int| 0 <= j < ls.len() ==> refused_live(h, cfg, #[trigger] ls[j])
}

} // verus!
