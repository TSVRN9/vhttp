//! A reset of a critical stream (RFC 9114 §6.2.1, RFC 9000 §3.2): the connection must end if it cut the stream short; if every byte was here
//! to the end, the reset may pass, and the bytes are still to be read (`master::critical_ends`, `master::dropped`; MM-148).
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::critic::debt::owing;
use crate::master::*;
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_refused::rfc_h3_close;
#[cfg(verus_keep_ghost)]
use h3::codes::H3_CLOSED_CRITICAL_STREAM;
#[cfg(verus_keep_ghost)]
use h3::conn::critical;
#[cfg(verus_keep_ghost)]
use h3::uni::kind_of_bytes;
use quic::frame::SpecFrame;

verus! {

/// What must end the connection may.
#[verifier::spinoff_prover]
pub proof fn lemma_ends_closed(h: Seq<Ev>, a: Seq<Act>)
    requires
        critical_ends(h, a),
    ensures
        critical_closed(h, a, H3_CLOSED_CRITICAL_STREAM),
{
    let g = frames_in(h, a);
    if !(stopped_by(g, 3) && !never_opened(frames_out(h, a), 3)) {
        let id = choose|id: u64| id % 4 == 2 && #[trigger] reset_early(g, id) && critical(kind_of_bytes(read_bytes(h, a, id)));
        assert(reset_by(g, id));
    }
}

/// MM-148 (fixed), which was too strict: a critical stream of the client's was whole when its reset came. Whatever the server had sent since,
/// it need not have closed for the reset; it may, with H3_CLOSED_CRITICAL_STREAM.
pub proof fn lemma_reset_after_all_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64)
    requires
        id % 4 == 2 && reset_by(frames_in(h, a), id) && critical(kind_of_bytes(read_bytes(h, a, id))),
        forall|y: u64| !#[trigger] reset_early(frames_in(h, a), y),
        !stopped_by(frames_in(h, a), 3),
        // nothing else ends it
        forall|y: u64, d: u64| !#[trigger] rfc_h3_close(h3_seen(h, l, a), y, h3_read(a, y).1, d),
        !must_end(h, cfg, l, a),
    ensures
        !must_close(h, cfg, l, a),
        broken(h, cfg, l, a, true, H3_CLOSED_CRITICAL_STREAM),
{
    lemma_reset_breaks(h, cfg, l, a, id);
    assert(!critical_ends(h, a));
    assert forall|d: u64| !#[trigger] app_ends(h, cfg, l, a, d) by {}
}

proof fn lemma_reset_breaks(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64)
    requires
        id % 4 == 2 && reset_by(frames_in(h, a), id) && critical(kind_of_bytes(read_bytes(h, a, id))),
    ensures
        broken(h, cfg, l, a, true, H3_CLOSED_CRITICAL_STREAM),
{
    assert(critical_closed(h, a, H3_CLOSED_CRITICAL_STREAM));
}

/// The breach: the reset cut a critical stream short. The connection must close.
pub proof fn lemma_cut_short_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, id: u64)
    requires
        id % 4 == 2 && reset_early(frames_in(h, a), id) && critical(kind_of_bytes(read_bytes(h, a, id))),
    ensures
        must_close(h, cfg, l, a),
        broken(h, cfg, l, a, true, H3_CLOSED_CRITICAL_STREAM),
{
    assert(critical_ends(h, a));
    assert(app_ends(h, cfg, l, a, H3_CLOSED_CRITICAL_STREAM));
    assert(reset_by(frames_in(h, a), id));
    lemma_reset_breaks(h, cfg, l, a, id);
}

/// Nor may the server let the bytes of the whole one lie: with them its end would be lost, which closes a critical stream just as well.
#[verifier::spinoff_prover]
pub proof fn lemma_whole_unread_rejects(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, id: u64)
    requires
        !ending(h, cfg, l, a) && !no_path(h, cfg, l, a),
        id % 4 == 2 && critical(kind_of_bytes(bytes_in(frames_in(h, a), id))) && !reset_early(frames_in(h, a), id),
        !stopped_by(frames_out(h, a), id),
        // once the end was read, what comes past it need not be (`Duty::Read`)
        !h3_read(a, id).1,
        h3_read(a, id).0 < bytes_in(frames_in(h, a), id).len() || ended_at(frames_in(h, a), id, h3_read(a, id).0),
    ensures
        !asleep_ok(h, cfg, l, a, until),
{
    lemma_whole_kept(frames_in(h, a), id);
    if h3_read(a, id).0 < bytes_in(frames_in(h, a), id).len() {
        lemma_read_due(h, cfg, l, a, until, id);
        crate::critic::debt::lemma_debt(h, cfg, l, a, until, Duty::Read(id, h3_read(a, id).0));
    } else {
        lemma_fin_due(h, cfg, l, a, until, id);
        crate::critic::debt::lemma_debt(h, cfg, l, a, until, Duty::Fin(id));
    }
}

proof fn lemma_whole_kept(g: Seq<Fr>, id: u64)
    requires
        id % 4 == 2 && critical(kind_of_bytes(bytes_in(g, id))) && !reset_early(g, id),
    ensures
        id % 2 == 0 && !dropped(g, id),
{
}

#[verifier::spinoff_prover]
proof fn lemma_read_due(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, id: u64)
    requires
        !ending(h, cfg, l, a) && !no_path(h, cfg, l, a),
        id % 2 == 0 && !dropped(frames_in(h, a), id) && !stopped_by(frames_out(h, a), id),
        !h3_read(a, id).1 && h3_read(a, id).0 < bytes_in(frames_in(h, a), id).len(),
    ensures
        owing(h, cfg, l, a, until, Duty::Read(id, h3_read(a, id).0)),
{
    hide(tls);
    reveal(owing);
}

#[verifier::spinoff_prover]
proof fn lemma_fin_debt(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, id: u64)
    requires
        !ending(h, cfg, l, a) && !no_path(h, cfg, l, a),
        id % 2 == 0 && !dropped(frames_in(h, a), id) && !stopped_by(frames_out(h, a), id),
        ended_at(frames_in(h, a), id, h3_read(a, id).0) && !h3_read(a, id).1,
    ensures
        debt(h, cfg, l, a, until, Duty::Fin(id)),
{
    hide(tls);
}

proof fn lemma_fin_able(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, id: u64)
    ensures
        able(h, cfg, l, a, Duty::Fin(id)),
{
}

#[verifier::spinoff_prover]
proof fn lemma_fin_due(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, until: Option<u64>, id: u64)
    requires
        !ending(h, cfg, l, a) && !no_path(h, cfg, l, a),
        id % 2 == 0 && !dropped(frames_in(h, a), id) && !stopped_by(frames_out(h, a), id),
        ended_at(frames_in(h, a), id, h3_read(a, id).0) && !h3_read(a, id).1,
    ensures
        owing(h, cfg, l, a, until, Duty::Fin(id)),
{
    lemma_fin_debt(h, cfg, l, a, until, id);
    lemma_fin_able(h, cfg, l, a, until, id);
    reveal(owing);
}


/// MM-148: a reset does not always cut a stream short. Two frames of the client's, the stream's bytes `b` and then the reset. If the first has the FIN the stream is whole.
pub proof fn lemma_any_reset_cuts_rejects(g: Seq<Fr>, id: u64, b: Seq<u8>, whole: bool)
    requires
        g.len() == 2,
        g[0].f == (SpecFrame::Stream { stream_id: id, offset: 0, data: b, fin: whole }),
        g[1].f matches SpecFrame::ResetStream { stream_id, .. } && stream_id == id,
    ensures
        reset_by(g, id),
        reset_early(g, id) == !whole,
{
    let q = g.take(1);
    assert(q[0] == g[0]);
    assert(g[1].f is ResetStream);
    assert(bytes_in(q, id) == b) by {
        reveal_with_fuel(stream_chunks, 3);
        assert(q.drop_last() =~= Seq::<Fr>::empty());
        assert(stream_chunks(q, id) =~= Seq::empty().push((0nat, b)));
        crate::critic::alert::lemma_one_chunk(b);
    }
    if whole {
        assert(q[0].f is Stream);
        assert(ended_at(q, id, b.len()));
        assert forall|i: int| 0 <= i < g.len() && (#[trigger] g[i]).f is ResetStream implies whole_in(g.take(i), id) by {
            assert(i == 1);
        }
    } else {
        assert(!whole_in(q, id)) by {
            assert forall|n: nat| !#[trigger] ended_at(q, id, n) by {}
        }
        assert(!whole_in(g.take(1), id));
    }
}

} // verus!
