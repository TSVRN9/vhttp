//! `paths_walk::frames_told` of a 1-RTT packet's frames as the server takes them (row mm-rec-paths, docs/areas/cl-recpaths.md). The
//! server's side is `quic::api_spec::ld_resp::moved_chain`: recovery's history and the path table before and after each frame. Here
//! the table says of each path what the acts do of its address, before each frame (`frame_agree`), so that a PATH_RESPONSE starts a
//! path again iff it confirms that path's address; but where the acts first validate an address by an answer whose challenge the
//! path for it did not hold, or another path held too (`frame_kept`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::amps::{asked_to, no_drop};
use crate::master::*;
use crate::paths_fated::same_confirms;
use crate::paths_walk::*;
use crate::slot_paths::addrs_apart;
use crate::theorem::*;
use quic::api::recovery::AckTp;
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_frames::{lemma_idle_refl};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_resp::{frame_moved, moved_chain, newly, resp_reset, resp_step};
#[cfg(verus_keep_ghost)]
use quic::api_spec::ld_run::LdRun;
#[cfg(verus_keep_ghost)]
use quic::conn::{chal_same, known_path, paths_took};
#[cfg(verus_keep_ghost)]
use quic::path::{lemma_recent_sent, recent, sent_elsewhere, sole_taker};
#[cfg(verus_keep_ghost)]
use quic::api_spec::chals_by::{asked_data, lemma_newest_taken};
#[cfg(verus_keep_ghost)]
use quic::api_spec::path_run::path_ran;
use quic::datagram::PathId;
use quic::frame::SpecFrame;
use quic::path::Paths;
use quic::payload::PacketKind;

verus! {

/// The table `pa` says of each path of `m` what the acts `a` do of its address: validated, and no challenge but one sent there.
/// Its paths are those of `m`, and the handshake's is validated.
/// Each data a path not yet validated takes counts for its address: it is one of the newest that the acts sent there.
pub open spec fn takes_counted(h: Seq<Ev>, a: Seq<Act>, pa: Paths, m: Map<PathId, Addr>) -> bool {
    forall|p: PathId, d: [u8; 8]| m.contains_key(p) && !(pa.state_spec(p) is Validated) && #[trigger] quic::path::takes(pa.path(p), d) ==> answer_counts(h, a, m[p],
        d@, false)
}

pub open spec fn frame_agree(h: Seq<Ev>, a: Seq<Act>, pa: Paths, hs: PathId, m: Map<PathId, Addr>) -> bool {
    &&& forall|p: PathId| #[trigger] pa.has(p) <==> m.contains_key(p)
    &&& forall|p: PathId| #[trigger] m.contains_key(p) ==> (pa.state_spec(p) is Validated <==> validated(h, a, m[p]))
    &&& forall|p: PathId, d: [u8; 8]| m.contains_key(p) && #[trigger] quic::path::takes(pa.path(p), d) ==> asked_to(h, a, d@, m[p])
    &&& crate::counted::takes_counted(h, a, pa, m)
    &&& pa.has(hs) ==> pa.state_spec(hs) is Validated
}

/// No answer is lost at frame `n` of the packet that `o` opened, the table before it `pa`: each address that the acts first validate
/// by it is one whose path alone would take the answer (`quic::path::sole_taker`).
pub open spec fn frame_kept(h: Seq<Ev>, q: Seq<Act>, o: Act, n: int, pa: Paths, m: Map<PathId, Addr>) -> bool {
    forall|p: PathId| #[trigger] m.contains_key(p) && !validated(h, q.push(cut_to(o, n)), m[p]) && validated(h, q.push(cut_to(o, n + 1)), m[p])
        ==> exists|d: [u8; 8]| #[trigger] quic::path::takes(pa.path(p), d) && o->Opened_p.frames[n] == SpecFrame::PathResponse(d@) && sole_taker(pa, p, d)
}

/// No answer is lost at frame `n`, the table before it agreeing with the acts: what counts at an address and at no other was
/// sent by its path, among its newest, and by no other path (`counted::claims_told`); and a path never validated takes each of
/// those (`chals_by::lemma_newest_taken`).
#[verifier::spinoff_prover]
pub proof fn lemma_frame_is_kept(h: Seq<Ev>, q: Seq<Act>, o: Act, n: int, m: Map<PathId, Addr>, d: LdRun, e: LdRun, pa: Paths, pb: Paths, hs: PathId, path: PathId, now: u64, tp: AckTp)
    requires
        o is Opened,
        o->Opened_p.kind is OneRtt,
        0 <= n < o->Opened_p.frames.len(),
        no_drop(q),
        addrs_apart(m),
        frame_moved(d, e, pa, pb, hs, path, (PacketKind::OneRtt, o->Opened_p.frames[n]), now, tp),
        frame_agree(h, q.push(cut_to(o, n)), pa, hs, m),
        pa.wf(),
    ensures
        frame_kept(h, q, o, n, pa, m),
{
    let x = q.push(cut_to(o, n));
    let f = o->Opened_p.frames[n];
    assert forall|p: PathId| #[trigger] m.contains_key(p) && !validated(h, x, m[p]) && validated(h, q.push(cut_to(o, n + 1)), m[p]) implies exists|a: [u8; 8]|
        #[trigger] quic::path::takes(pa.path(p), a) && f == SpecFrame::PathResponse(a@) && sole_taker(pa, p, a) by {
        lemma_cut_valid(h, q, o, n, m[p]);
        let y = f->PathResponse_0;
        assert(f is PathResponse && answer_counts(h, q, m[p], y, false));
        assert(resp_step(d, e, pa, pb, y));
        let a = choose|a: [u8; 8]| a@ == y && #[trigger] quic::path::response_data(pa, pb, a);
        assert(a@ == y);
        assert(no_drop(x)) by {
            assert forall|i: int| 0 <= i < x.len() implies !((#[trigger] x[i]) is Dropped) by {
                if i < q.len() {
                    assert(x[i] == q[i]);
                }
            }
        }
        crate::counted::lemma_asks_unsent_push(h, q, cut_to(o, n), m[p]);
        assert(counted_at(h, x, m[p], a@, false));
        assert(crate::counted::claims_told(h, x, pa, m)) by {
            reveal(crate::counted::takes_counted);
        }
        let p2 = choose|p2: PathId| #[trigger] m.contains_key(p2) && m[p2] == m[p] && pa.has(p2) && recent(pa.path(p2), a);
        assert(p2 == p);
        assert(!(pa.state_spec(p) is Validated));
        lemma_recent_taken(pa, p, a);
        if sent_elsewhere(pa, p, a) {
            let r = choose|r: PathId| r != p && #[trigger] pa.has(r) && recent(pa.path(r), a);
            assert(m.contains_key(r));
            assert(counted_at(h, x, m[r], a@, false));
            assert(m[r] != m[p]);
            crate::counted::lemma_asks_unsent_push(h, q, cut_to(o, n), m[r]);
            crate::amps::lemma_since_all(h, q, m[r]);
            assert(counted_at(h, since_drop(h, q, m[r]), m[r], a@, false));
            reveal(counted_elsewhere);
            assert(counted_elsewhere(h, q, m[p], a@));
        }
    }
}

/// A path not validated takes each data it sent among its newest.
pub proof fn lemma_recent_taken(pa: Paths, p: PathId, a: [u8; 8])
    requires
        pa.wf(),
        pa.has(p),
        !(pa.state_spec(p) is Validated),
        recent(pa.path(p), a),
    ensures
        quic::path::takes(pa.path(p), a),
{
    pa.lemma_wf();
    let x = pa.path(p);
    assert(quic::path::path_ok(x));
    pa.lemma_val(p);
    reveal(path_ran);
    lemma_recent_sent(x, a);
    let s = asked_data(x.amp_trace);
    let k = choose|k: int| 0 <= k < s.len() && s.len() - 1 - quic::path::MAX_PAST <= k && #[trigger] s[k] == a@;
    let b = lemma_newest_taken(x, k);
    assert(b =~= a);
}

/// The cut with one frame more answers, besides, what that frame does.
pub(crate) proof fn lemma_cut_resp(o: Act, n: int, d: Seq<u8>)
    requires
        o is Opened,
        0 <= n < o->Opened_p.frames.len(),
    ensures
        answered_by(cut_to(o, n + 1), d) <==> answered_by(cut_to(o, n), d) || o->Opened_p.frames[n] == SpecFrame::PathResponse(d),
{
    let fs = o->Opened_p.frames;
    assert(fs.take(n + 1) =~= fs.take(n).push(fs[n]));
    let y = SpecFrame::PathResponse(d);
    if fs.take(n).contains(y) {
        let i = choose|i: int| 0 <= i < n && fs.take(n)[i] == y;
        assert(fs.take(n + 1)[i] == y);
    }
    if fs[n] == y {
        assert(fs.take(n + 1)[n] == y);
    }
    if fs.take(n + 1).contains(y) {
        let i = choose|i: int| 0 <= i < n + 1 && #[trigger] fs.take(n + 1)[i] == y;
        assert(i < n ==> fs.take(n)[i] == y);
    }
}

/// The acts with the first `n + 1` frames validate what they did with the first `n`, and where the frame is a PATH_RESPONSE, the
/// addresses that its data counts for.
pub(crate) proof fn lemma_cut_valid(h: Seq<Ev>, q: Seq<Act>, o: Act, n: int, to: Addr)
    requires
        o is Opened,
        0 <= n < o->Opened_p.frames.len(),
        no_drop(q),
    ensures
        validated(h, q.push(cut_to(o, n + 1)), to) <==> validated(h, q.push(cut_to(o, n)), to) || (o->Opened_p.frames[n] matches SpecFrame::PathResponse(y)
            && answer_counts(h, q, to, y, false)),
{
    let (x, z) = (q.push(cut_to(o, n)), q.push(cut_to(o, n + 1)));
    assert(x.drop_last() =~= q && z.drop_last() =~= q);
    assert(no_drop(x)) by {
        assert forall|i: int| 0 <= i < x.len() implies !((#[trigger] x[i]) is Dropped) by {
            if i < q.len() {
                assert(x[i] == q[i]);
            }
        }
    }
    assert(no_drop(z)) by {
        assert forall|i: int| 0 <= i < z.len() implies !((#[trigger] z[i]) is Dropped) by {
            if i < q.len() {
                assert(z[i] == q[i]);
            }
        }
    }
    crate::amps::lemma_since_all(h, x, to);
    crate::amps::lemma_since_all(h, z, to);
    let f = o->Opened_p.frames[n];
    let fs = o->Opened_p.frames.take(n);
    assert(o->Opened_p.frames.take(n + 1) =~= fs.push(f));
    crate::counted::lemma_contains_push(fs, f);
    assert forall|d: Seq<u8>| #![trigger answered_by(cut_to(o, n + 1), d)] #![trigger answered_by(cut_to(o, n), d)] answered_by(cut_to(o, n + 1), d) == (answered_by(cut_to(o, n), d)
        || f == SpecFrame::PathResponse(d)) by {}
    if f is PathResponse {
        let y = f->PathResponse_0;
        assert(answered_by(cut_to(o, n + 1), y));
    }
    crate::counted::lemma_answered_push(h, q, cut_to(o, n), to, false);
    crate::counted::lemma_answered_push(h, q, cut_to(o, n + 1), to, false);
    let hs = |a: Seq<Act>| exists|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == to);
    assert(hs(x) <==> hs(z)) by {
        if hs(x) {
            let i = choose|i: int| 0 <= i < x.len() && ((#[trigger] x[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == to);
            assert(i < q.len() ==> z[i] == x[i]);
            assert(z[i] matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == to);
        }
        if hs(z) {
            let i = choose|i: int| 0 <= i < z.len() && ((#[trigger] z[i]) matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == to);
            assert(i < q.len() ==> z[i] == x[i]);
            assert(x[i] matches Act::Opened { at, p, .. } && p.kind is Handshake && ev_peer(h[at]) == to);
        }
    }
}

/// A challenge sent to an address is one the acts asked there, whatever is being opened.
pub(crate) proof fn lemma_cut_asked(h: Seq<Ev>, q: Seq<Act>, o: Act, n: int, d: Seq<u8>, to: Addr)
    requires
        o is Opened,
    ensures
        asked_to(h, q.push(cut_to(o, n)), d, to) == asked_to(h, q, d, to),
{
    let x = q.push(cut_to(o, n));
    assert(x.drop_last() =~= q);
    assert(frames_out(h, x) =~= frames_out(h, q));
}

/// Frame `n`: the table after it agrees with the acts, and recovery started a path again iff the frame confirmed its address.
#[verifier::spinoff_prover]
proof fn lemma_frame_told(h: Seq<Ev>, q: Seq<Act>, o: Act, n: int, m: Map<PathId, Addr>, d: LdRun, e: LdRun, pa: Paths, pb: Paths, hs: PathId, path: PathId, now: u64, tp: AckTp)
    requires
        o is Opened,
        o->Opened_p.kind is OneRtt,
        0 <= n < o->Opened_p.frames.len(),
        no_drop(q),
        addrs_apart(m),
        frame_moved(d, e, pa, pb, hs, path, (PacketKind::OneRtt, o->Opened_p.frames[n]), now, tp),
        frame_agree(h, q.push(cut_to(o, n)), pa, hs, m),
        frame_kept(h, q, o, n, pa, m),
    ensures
        frame_agree(h, q.push(cut_to(o, n + 1)), pb, hs, m),
        reset_told(h, q, o, n, m, d, e),
{
    let (x, z) = (q.push(cut_to(o, n)), q.push(cut_to(o, n + 1)));
    let f = o->Opened_p.frames[n];
    assert(x.drop_last() =~= q && z.drop_last() =~= q);
    assert(x.last() matches Act::Opened { p, .. } && p.kind is OneRtt);
    assert(z.last() matches Act::Opened { p, .. } && p.kind is OneRtt);
    assert forall|p: PathId| #[trigger] pb.has(p) == pa.has(p) by {
        assert(pb.ids() == pa.ids());
    }
    // the table after the frame takes no challenge it did not, and validates by this frame only what took its data
    assert forall|p: PathId| #[trigger] m.contains_key(p) implies chal_same(pa.path(p), pb.path(p)) && (!(pa.state_spec(p) is Validated) && pb.state_spec(p) is Validated
        ==> exists|a: [u8; 8]| #[trigger] quic::path::takes(pa.path(p), a) && f == SpecFrame::PathResponse(a@) && !sent_elsewhere(pa, p, a)) by {
        assert(pa.has(p) && pb.has(p));
        assert(known_path(pa, p) == pa.path(p));
        match f {
            SpecFrame::PathResponse(y) => {
                assert(resp_step(d, e, pa, pb, y));
                let a = choose|a: [u8; 8]| a@ == y && #[trigger] quic::path::response_data(pa, pb, a);
                assert(a@ == y);
                if !(pa.state_spec(p) is Validated) && pb.state_spec(p) is Validated {
                    assert(sole_taker(pa, p, a));
                    assert(quic::path::takes(pa.path(p), a));
                }
            },
            _ => {
                reveal(paths_took);
                assert(pb.has(p));
                if !(pa.state_spec(p) is Validated) && pb.state_spec(p) is Validated {
                    assert(p != hs);
                    let j = choose|j: int| 0 <= j < seq![f].len() && (#[trigger] seq![f][j] matches SpecFrame::PathResponse(y) && exists|a: [u8; 8]| a@ == y
                        && #[trigger] quic::path::takes(pa.path(p), a));
                    assert(false);
                }
            },
        }
    }
    assert forall|p: PathId| #[trigger] m.contains_key(p) implies (pb.state_spec(p) is Validated <==> validated(h, z, m[p])) by {
        lemma_cut_valid(h, q, o, n, m[p]);
        assert(pa.has(p));
        if pb.state_spec(p) is Validated && !(pa.state_spec(p) is Validated) {
            let a = choose|a: [u8; 8]| #[trigger] quic::path::takes(pa.path(p), a) && f == SpecFrame::PathResponse(a@) && !sent_elsewhere(pa, p, a);
            if !validated(h, x, m[p]) {
                assert(answer_counts(h, x, m[p], a@, false)) by {
                    reveal(crate::counted::takes_counted);
                    assert(no_drop(x)) by {
                        assert forall|i: int| 0 <= i < x.len() implies !((#[trigger] x[i]) is Dropped) by {
                            if i < q.len() {
                                assert(x[i] == q[i]);
                            }
                        }
                    }
                    assert(crate::counted::claims_told(h, x, pa, m));
                    crate::counted::lemma_sole_counts(h, x, pa, m, p, a);
                }
                // counted before the frame, so before the packet: no act between sent a challenge or forgot a path
                reveal(counted_elsewhere);
                assert forall|y: Addr| #[trigger] counted_at(h, since_drop(h, q, y), y, a@, false) == counted_at(h, since_drop(h, x, y), y, a@, false) by {
                    crate::amps::lemma_since_all(h, q, y);
                    crate::amps::lemma_since_all(h, x, y);
                    crate::counted::lemma_asks_unsent_push(h, q, cut_to(o, n), y);
                }
                crate::counted::lemma_asks_unsent_push(h, q, cut_to(o, n), m[p]);
            } else {
                assert(validated(h, z, m[p])) by {
                    lemma_cut_valid(h, q, o, n, m[p]);
                }
            }
        }
        if validated(h, z, m[p]) && !validated(h, x, m[p]) {
            let a = choose|a: [u8; 8]| #[trigger] quic::path::takes(pa.path(p), a) && f == SpecFrame::PathResponse(a@) && sole_taker(pa, p, a);
            lemma_taken(d, e, pa, pb, p, a);
        }
    }
    assert forall|p: PathId, a: [u8; 8]| m.contains_key(p) && #[trigger] quic::path::takes(pb.path(p), a) implies asked_to(h, z, a@, m[p]) by {
        assert(chal_same(pa.path(p), pb.path(p)));
        assert(quic::path::takes(pa.path(p), a));
        lemma_cut_asked(h, q, o, n, a@, m[p]);
        lemma_cut_asked(h, q, o, n + 1, a@, m[p]);
    }
    assert(crate::counted::takes_counted(h, z, pb, m)) by {
        assert forall|p: PathId, a: [u8; 8]| m.contains_key(p) && #[trigger] quic::path::takes(pb.path(p), a) implies quic::path::takes(pa.path(p), a) by {
            assert(chal_same(pa.path(p), pb.path(p)));
        }
        assert forall|p: PathId, a: [u8; 8]| m.contains_key(p) && pa.has(p) && #[trigger] recent(pa.path(p), a) implies pb.has(p) && recent(pb.path(p), a) by {
            assert(chal_same(pa.path(p), pb.path(p)));
        }
        assert forall|p: PathId, a: [u8; 8]| m.contains_key(p) && pb.has(p) && #[trigger] recent(pb.path(p), a) implies pa.has(p) && recent(pa.path(p), a) by {
            assert(pa.has(p));
            assert(chal_same(pa.path(p), pb.path(p)));
        }
        crate::counted::lemma_counted_table(h, x, pa, pb, m);
        assert forall|to: Addr| #[trigger] asks_sent_to(h, z, to) == asks_sent_to(h, x, to) by {
            crate::counted::lemma_asks_unsent_push(h, q, cut_to(o, n), to);
            crate::counted::lemma_asks_unsent_push(h, q, cut_to(o, n + 1), to);
        }
        assert forall|to: Addr| validated(h, x, to) implies #[trigger] validated(h, z, to) by {
            lemma_cut_valid(h, q, o, n, to);
        }
        crate::counted::lemma_counted_acts(h, x, z, pb, m);
    }
    assert(pb.has(hs) ==> pb.state_spec(hs) is Validated) by {
        assert(pa.has(hs) == pb.has(hs));
    }
    // recovery
    if let SpecFrame::PathResponse(y) = f {
        assert(resp_step(d, e, pa, pb, y));
        assert forall|p: PathId| #[trigger] m.contains_key(p) implies (confirms(h, z, m[p]) != confirms(h, x, m[p]) <==> !(pa.state_spec(p) is Validated)
            && pb.state_spec(p) is Validated) && (confirms(h, z, m[p]) != confirms(h, x, m[p]) ==> !confirms(h, x, m[p]) && confirms(h, z, m[p])) by {
            lemma_cut_valid(h, q, o, n, m[p]);
            assert(pa.has(p));
            assert(validated(h, q, m[p]) ==> validated(h, x, m[p])) by {
                if validated(h, q, m[p]) {
                    lemma_cut_grew(h, q, o, n, m[p]);
                }
            }
        }
        if exists|p: PathId| #[trigger] resp_reset(d, e, pa, pb, p) {
            let p = choose|p: PathId| #[trigger] resp_reset(d, e, pa, pb, p);
            assert(newly(pa, pb, p));
            assert(m.contains_key(p));
            assert(quic::api_spec::evict::path_slot(p) == p) by {
                assert(p < quic::path::MAX_PATHS);
                vstd::arithmetic::div_mod::lemma_small_mod(p as nat, quic::path::MAX_PATHS as nat);
            }
            assert forall|p2: PathId| #[trigger] m.contains_key(p2) && p2 != p implies confirms(h, z, m[p2]) == confirms(h, x, m[p2]) by {
                if confirms(h, z, m[p2]) != confirms(h, x, m[p2]) {
                    assert(pa.has(p2));
                    assert(newly(pa, pb, p2));
                }
            }
            assert(resets_at(h, q, o, n, m, d, e, p));
        } else {
            assert(e == d);
            assert forall|p: PathId| #[trigger] m.contains_key(p) implies confirms(h, z, m[p]) == confirms(h, x, m[p]) by {
                if confirms(h, z, m[p]) != confirms(h, x, m[p]) {
                    assert(pa.has(p));
                    assert(newly(pa, pb, p));
                }
            }
            assert(same_confirms(h, q, o, n, m));
        }
    }
}

/// The path that would alone take the data is validated by the response.
proof fn lemma_taken(d: LdRun, e: LdRun, pa: Paths, pb: Paths, p: PathId, a: [u8; 8])
    requires
        resp_step(d, e, pa, pb, a@),
        pa.has(p),
        sole_taker(pa, p, a),
    ensures
        pb.state_spec(p) is Validated,
{
    let b = choose|b: [u8; 8]| b@ == a@ && #[trigger] quic::path::response_data(pa, pb, b);
    assert(b =~= a);
    assert(pb.state_spec(p) is Validated);
}

/// What was validated before the packet is validated with any of its frames.
proof fn lemma_cut_grew(h: Seq<Ev>, q: Seq<Act>, o: Act, n: int, to: Addr)
    requires
        o is Opened,
        no_drop(q),
        validated(h, q, to),
    ensures
        validated(h, q.push(cut_to(o, n)), to),
{
    crate::counted::lemma_valid_push(h, q, cut_to(o, n), to);
}

/// The frames of a 1-RTT packet as the server took them, through the states `ts` (`moved_chain`): if the table agrees with the acts where the packet begins, the walk's hypothesis holds of the first `n`, and the table
/// after them still agrees.
pub proof fn lemma_chain_told(h: Seq<Ev>, q: Seq<Act>, o: Act, m: Map<PathId, Addr>, ts: Seq<(LdRun, Paths)>, hs: PathId, path: PathId, n: int, now: u64, tp: AckTp)
    requires
        o is Opened,
        o->Opened_p.kind is OneRtt,
        0 <= n <= o->Opened_p.frames.len(),
        no_drop(q),
        addrs_apart(m),
        moved_chain(ts, hs, path, PacketKind::OneRtt, o->Opened_p.frames, now, tp),
        frame_agree(h, q.push(cut_to(o, 0)), ts[0].1, hs, m),
        ts[0].1.wf(),
    ensures
        frames_told(h, q, o, m, ts[0].0, ts[n].0, n, now, tp),
        frame_agree(h, q.push(cut_to(o, n)), ts[n].1, hs, m),
        ts[n].1.wf(),
    decreases n,
{
    reveal_with_fuel(frames_told, 1);
    lemma_idle_refl(ts[n].0);
    if n > 0 {
        lemma_chain_told(h, q, o, m, ts, hs, path, n - 1, now, tp);
        let (a, b) = (ts[n - 1], ts[n - 1 + 1]);
        assert(frame_moved(a.0, b.0, a.1, b.1, hs, path, (PacketKind::OneRtt, o->Opened_p.frames[n - 1]), now, tp));
        lemma_frame_is_kept(h, q, o, n - 1, m, a.0, b.0, a.1, b.1, hs, path, now, tp);
        lemma_frame_told(h, q, o, n - 1, m, a.0, b.0, a.1, b.1, hs, path, now, tp);
        assert(quic::api_spec::ld_frames::ld_frame(a.0, b.0, (o->Opened_p.kind, o->Opened_p.frames[n - 1]), now, tp));
    }
}

} // verus!
