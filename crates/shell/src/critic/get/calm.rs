//! Nothing the client sends in the good run breaks a rule, so the connection is not ending before the client's close.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::critic::alert::lemma_one_chunk;
#[cfg(verus_keep_ghost)]
use crate::critic::get::folds::*;
#[cfg(verus_keep_ghost)]
use crate::critic::get::run::*;
#[cfg(verus_keep_ghost)]
use crate::critic::get::state::*;
#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::ack::{ack_contains, ack_range};
#[cfg(verus_keep_ghost)]
use quic::frame::SpecFrame;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use tls::flight::Level;

verus! {

/// `one(n)` acknowledges `n` alone.
pub proof fn lemma_one(n: u64)
    ensures
        forall|m: u64| #[trigger] ack_contains(one(n)->Ack_0, m) <==> m == n,
{
    let x = one(n)->Ack_0;
    assert(ack_range(x, -1).0 == n && ack_range(x, -1).1 == n);
}

pub open spec fn calm_run(r: Run) -> bool {
    &&& roomy_run(r) && tls_good(r) && events_good(r) && http_good(r)
}

/// The same of the whole run.
pub open spec fn good_run(r: Run) -> bool {
    calm_run(r) && !r.short && (lossy(r) ==> r.est == rtt(hist(r), r.cfg, life(r), upto(r, 17), r.from) && r.mad == their_mad(tls(hist(r), r.cfg, life(r), upto(r, 17)).1))
}

/// The chunks of the request's stream.
pub proof fn lemma_req_bytes(r: Run, n: nat)
    requires
        within(r, n),
        roomy_run(r),
    ensures
        n >= 9 ==> bytes_in(frames_in(hist(r), upto(r, n)), 0) == r.req,
        n >= 9 ==> ended_at(frames_in(hist(r), upto(r, n)), 0, r.req.len()),
{
    if n >= 9 {
        lemma_got(r, n);
        let g = got(r, n);
        reveal_with_fuel(stream_chunks, 9);
        assert(g.drop_last().len() == g.len() - 1);
        lemma_one_chunk(r.req);
        let e = Seq::<(nat, Seq<u8>)>::empty();
        assert(stream_chunks(g, 0) =~= e.push((0nat, r.req)));
        assert(g[4].f == c_get(r).frames[1]);
    }
}

/// The bytes of the client's control stream.
pub proof fn lemma_ctrl_bytes(r: Run, n: nat)
    requires
        within(r, n),
        roomy_run(r),
    ensures
        n >= 9 ==> bytes_in(frames_in(hist(r), upto(r, n)), 2) == c_ctrl(),
{
    if n >= 9 {
        lemma_got(r, n);
        let g = got(r, n);
        reveal_with_fuel(stream_chunks, 9);
        assert(g.drop_last().len() == g.len() - 1);
        lemma_one_chunk(c_ctrl());
        let e = Seq::<(nat, Seq<u8>)>::empty();
        assert(stream_chunks(g, 2) =~= e.push((0nat, c_ctrl())));
    }
}

/// How far HTTP/3 has read stream `id`.
pub open spec fn read_at(r: Run, n: nat, id: u64) -> (nat, bool) {
    if n >= 10 && id == 0 {
        (r.req.len(), true)
    } else if n >= 11 && id == 2 {
        (3, false)
    } else {
        (0, false)
    }
}

pub proof fn lemma_read(r: Run, n: nat)
    requires
        within(r, n),
        roomy_run(r),
    ensures
        forall|id: u64| #[trigger] h3_read(upto(r, n), id) == read_at(r, n, id),
        n >= 10 ==> read_bytes(hist(r), upto(r, n), 0) == r.req,
        n >= 11 ==> read_bytes(hist(r), upto(r, n), 2) == c_ctrl(),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_upto(r, m);
        lemma_read(r, m);
        lemma_each(m as int);
        assert forall|id: u64| #[trigger] h3_read(upto(r, n), id) == read_at(r, n, id) by {
            assert(h3_read(upto(r, m), id) == read_at(r, m, id));
        }
    }
    lemma_req_bytes(r, n);
    lemma_ctrl_bytes(r, n);
    assert(r.req.take(r.req.len() as int) =~= r.req);
    assert(c_ctrl().take(3) =~= c_ctrl());
}

proof fn lemma_read_ids(r: Run, n: nat)
    requires
        within(r, n),
    ensures
        forall|id: u64| #[trigger] read_ids(upto(r, n)).contains(id) == (n >= 10 && id == 0 || n >= 11 && id == 2),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_upto(r, m);
        lemma_read_ids(r, m);
        lemma_each(m as int);
        assert forall|id: u64| #[trigger] read_ids(upto(r, n)).contains(id) == (n >= 10 && id == 0 || n >= 11 && id == 2) by {
            assert(read_ids(upto(r, m)).contains(id) == (m >= 10 && id == 0 || m >= 11 && id == 2));
        }
    }
}

/// The request ends in no error of the connection.
proof fn lemma_req_calm(r: Run, t: h3::api_spec::h3_refused::RfcH3Trace, c: u64)
    requires
        http_good(r),
        t.req[0] == r.req,
    ensures
        !h3::api_spec::h3_refused::rfc_h3_close(t, 0, true, c),
{
    reveal(http_good);
}

proof fn lemma_seen(r: Run, n: nat)
    requires
        10 <= n,
        within(r, n),
        roomy_run(r),
    ensures
        h3_seen(hist(r), life(r), upto(r, n)).req[0] == r.req,
        n >= 11 ==> h3_seen(hist(r), life(r), upto(r, n)).uni[2] == c_ctrl(),
        forall|id: u64| #[trigger] h3_seen(hist(r), life(r), upto(r, n)).uni.contains_key(id) ==> id == 2,
{
    lemma_read(r, n);
    lemma_read_ids(r, n);
}

/// Nor does the client touch a critical stream.
proof fn lemma_uncritical(r: Run, n: nat)
    requires
        within(r, n),
        roomy_run(r),
    ensures
        forall|id: u64| !#[trigger] reset_by(frames_in(hist(r), upto(r, n)), id),
        forall|id: u64| !#[trigger] stopped_by(frames_in(hist(r), upto(r, n)), id),
{
    lemma_got(r, n);
    let g = got(r, n);
    assert forall|i: int| 0 <= i < g.len() implies !((#[trigger] g[i]).f is ResetStream) && !(g[i].f is StopSending) by {
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5 || i == 6 || i == 7);
    }
}

/// No HTTP/3 error.
proof fn lemma_h3_calm(r: Run, n: nat, c: u64)
    requires
        within(r, n),
        calm_run(r),
    ensures
        !broken(hist(r), r.cfg, life(r), upto(r, n), true, c),
{
    lemma_read(r, n);
    lemma_uncritical(r, n);
    let t = h3_seen(hist(r), life(r), upto(r, n));
    if n >= 10 {
        lemma_seen(r, n);
        lemma_req_calm(r, t, c);
        if n >= 11 {
            crate::critic::get::http::lemma_ctrl_calm(t, c);
        }
    }
    assert forall|id: u64| h3_read(upto(r, n), id).0 > 0 implies !#[trigger] h3::api_spec::h3_refused::rfc_h3_close(
        t,
        id,
        h3_read(upto(r, n), id).1,
        c,
    ) by {
        assert(id == 0 || n >= 11 && id == 2);
    }
}

proof fn lemma_no_streams(fs: Seq<Fr>, id: u64)
    requires
        forall|i: int| 0 <= i < fs.len() ==> !((#[trigger] fs[i]).f is Stream) && !(fs[i].f is ResetStream),
    ensures
        high(fs, id) == 0,
        high_all(fs) == 0,
    decreases fs.len(),
{
    if fs.len() > 0 {
        assert(fs.last() == fs[fs.len() - 1]);
        assert forall|i: int| 0 <= i < fs.drop_last().len() implies !((#[trigger] fs.drop_last()[i]).f is Stream) && !(fs.drop_last()[i].f is ResetStream) by {
            assert(fs.drop_last()[i] == fs[i]);
        }
        lemma_no_streams(fs.drop_last(), id);
    }
}

/// What was received before the request: no stream data but the control stream's.
pub proof fn lemma_no_data(r: Run)
    requires
        roomy_run(r),
    ensures
        high(got(r, 8).push(got(r, 12)[3]), 0) == 0,
        high_all(got(r, 8).push(got(r, 12)[3])) == 3,
        high(got(r, 8), 2) == 0 && high_all(got(r, 8)) == 0,
{
    let e = got(r, 8);
    let g = e.push(got(r, 12)[3]);
    assert forall|i: int| 0 <= i < e.len() implies !((#[trigger] e[i]).f is Stream) && !(e[i].f is ResetStream) by {
        assert(i == 0 || i == 1 || i == 2);
    }
    lemma_no_streams(e, 0);
    lemma_no_streams(e, 2);
    assert(g.last().f == c_get(r).frames[0]);
    assert(g.drop_last() =~= e);
}

pub proof fn lemma_limits(fs: Seq<Fr>, id: u64, m: u64)
    ensures
        max_data(fs, m) >= m,
        max_stream_data(fs, id, m) >= m,
        max_streams(fs, true, m) >= m,
        max_streams(fs, false, m) >= m,
    decreases fs.len(),
{
    if fs.len() > 0 {
        lemma_limits(fs.drop_last(), id, m);
    }
}

/// The control stream is within the limits we gave.
proof fn lemma_ctrl_fine(r: Run, no_id: bool, c: u64)
    requires
        roomy_run(r),
    ensures
        !frame_broken(r.cfg, no_id, got(r, 8), sent(r, 8), got(r, 12)[3], c),
{
    let g = got(r, 8);
    let s = sent(r, 8);
    let p = r.cfg.params@;
    lemma_no_data(r);
    lemma_limits(s, 2, p.initial_max_streams_uni);
    lemma_limits(s, 2, p.initial_max_stream_data_uni);
    lemma_limits(s, 2, p.initial_max_data);
    assert(got(r, 12)[3].f == c_get(r).frames[0]);
    assert forall|n: nat| !#[trigger] final_size(g, 2, n) by {
        assert forall|i: int| 0 <= i < g.len() implies !((#[trigger] g[i]).f is Stream) && !(g[i].f is ResetStream) by {
            assert(i == 0 || i == 1 || i == 2);
        }
    }
}

/// The request is within the limits we gave.
proof fn lemma_req_fine(r: Run, no_id: bool, c: u64)
    requires
        roomy_run(r),
    ensures
        !frame_broken(r.cfg, no_id, got(r, 8).push(got(r, 12)[3]), sent(r, 8), got(r, 12)[4], c),
{
    let g = got(r, 8).push(got(r, 12)[3]);
    let s = sent(r, 8);
    let p = r.cfg.params@;
    lemma_no_data(r);
    lemma_limits(s, 0, p.initial_max_streams_bidi);
    lemma_limits(s, 0, p.initial_max_stream_data_bidi_remote);
    lemma_limits(s, 0, p.initial_max_data);
    assert(got(r, 12)[4].f == c_get(r).frames[1]);
    assert forall|n: nat| !#[trigger] final_size(g, 0, n) by {
        assert forall|i: int| 0 <= i < g.len() implies !((#[trigger] g[i]).f matches SpecFrame::Stream { stream_id, .. } && stream_id == 0) && !(
        g[i].f is ResetStream) by {
            assert(i == 0 || i == 1 || i == 2 || i == 3);
        }
    }
}

/// Packet `i` of the client's breaks no rule.
proof fn lemma_act_calm(r: Run, n: nat, i: int, c: u64)
    requires
        within(r, n),
        roomy_run(r),
    ensures
        !act_broken(hist(r), r.cfg, upto(r, n), i, c),
{
    let h = hist(r);
    let a = upto(r, n);
    lemma_opened(r, n);
    if 0 <= i < n && a[i] is Opened {
        lemma_take(r, i as nat, n);
        lemma_take(r, (i + 1) as nat, n);
        lemma_got(r, i as nat);
        lemma_got(r, (i + 1) as nat);
        lemma_sent(r, i as nat);
        lemma_one(0);
        lemma_one(1);
        let g = got(r, i as nat);
        let all = got(r, (i + 1) as nat);
        let s = sent(r, i as nat);
        let no_id = first_scid(a).len() == 0;
        assert forall|j: int| g.len() <= j < all.len() implies !frame_broken(r.cfg, no_id, all.take(j), s, #[trigger] all[j], c) by {
            if i == 4 && j == 1 {
                assert(s[2].k is Handshake && s[2].pn == 0);
            } else if i == 8 && j == 3 {
                assert(all.take(3) =~= got(r, 8));
                lemma_ctrl_fine(r, no_id, c);
            } else if i == 8 && j == 4 {
                assert(all.take(4) =~= got(r, 8).push(got(r, 12)[3]));
                lemma_req_fine(r, no_id, c);
            } else if i == 8 && j == 5 {
                assert(s[3].k is OneRtt && s[3].pn == 0);
            } else if i == 16 && j == 6 {
                assert(s[6].k is OneRtt && s[6].pn == 1);
            } else {
                assert(i == 0 && j == 0 || i == 4 && j == 2 || i == 16 && j == 7);
            }
        }
    }
}

/// CRYPTO bytes that end by `n` leave none past it.
proof fn lemma_chunks_by(fs: Seq<Fr>, k: PacketKind, n: nat)
    requires
        forall|i: int| 0 <= i < fs.len() && (#[trigger] fs[i]).k == k ==> (fs[i].f matches SpecFrame::Crypto { offset, data } ==> offset + data.len() <= n),
    ensures
        forall|i: int| 0 <= i < crypto_chunks(fs, k).len() ==> (#[trigger] crypto_chunks(fs, k)[i]).0 + crypto_chunks(fs, k)[i].1.len() <= n,
    decreases fs.len(),
{
    if fs.len() > 0 {
        let q = fs.drop_last();
        assert(fs.last() == fs[fs.len() - 1]);
        assert forall|i: int| 0 <= i < q.len() && (#[trigger] q[i]).k == k implies (q[i].f matches SpecFrame::Crypto { offset, data } ==> offset
            + data.len() <= n) by {
            assert(q[i] == fs[i]);
        }
        lemma_chunks_by(q, k, n);
        let (c, d) = (crypto_chunks(q, k), crypto_chunks(fs, k));
        assert forall|i: int| 0 <= i < d.len() implies (#[trigger] d[i]).0 + d[i].1.len() <= n by {
            if i < c.len() {
                assert(d[i] == c[i]);
            } else {
                assert(fs[fs.len() - 1].k == k);
            }
        }
    }
}

/// What TLS was handed by act `n`.
proof fn lemma_fed_by(r: Run, n: nat)
    requires
        n <= 17,
    ensures
        tls_fed(upto(r, n), Level::Initial) == if n >= 2 { r.ch.len() } else { 0 },
        tls_fed(upto(r, n), Level::Handshake) == if n >= 6 { r.fin.len() } else { 0 },
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_upto(r, m);
        lemma_fed_by(r, m);
        lemma_each(m as int);
    }
}

/// The client sent no CRYPTO bytes past those TLS was handed.
proof fn lemma_none_past(r: Run, n: nat)
    requires
        within(r, n),
        roomy_run(r),
    ensures
        n >= 2 ==> !crypto_past(hist(r), upto(r, n), PacketKind::Initial, tls_fed(upto(r, n), Level::Initial)),
        n >= 6 ==> !crypto_past(hist(r), upto(r, n), PacketKind::Handshake, tls_fed(upto(r, n), Level::Handshake)),
{
    let g = got(r, n);
    lemma_got(r, n);
    lemma_fed_by(r, n);
    assert forall|i: int| 0 <= i < g.len() implies ((#[trigger] g[i]).f is Crypto ==> i == 0 && g[i].f == r.p.frames[0] && g[i].k is Initial || i == 2
        && g[i].f == c_fin(r).frames[1] && g[i].k is Handshake) by {
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5 || i == 6 || i == 7);
    }
    if n >= 2 {
        lemma_chunks_by(g, PacketKind::Initial, r.ch.len());
    }
    if n >= 6 {
        lemma_chunks_by(g, PacketKind::Handshake, r.fin.len());
    }
}

/// Nor does TLS hold any unread at a level it left.
proof fn lemma_none_behind(r: Run, n: nat)
    requires
        within(r, n),
        calm_run(r),
    ensures
        !left_behind(hist(r), r.cfg, life(r), upto(r, n)),
{
    lemma_none_past(r, n);
    lemma_tls(r, n);
    reveal(events_good);
}

/// No rule of QUIC or TLS is broken where none of the ways of `broken` is there (split from `lemma_quic_calm` for the rlimit).
proof fn lemma_unbroken(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, c: u64)
    requires
        forall|i: int| 0 <= i < a.len() ==> !((#[trigger] a[i]) is Refused),
        forall|i: int| !#[trigger] act_broken(h, cfg, a, i, c),
        tls(h, cfg, l, a).2 is None,
        !left_behind(h, cfg, l, a),
        peer_params(tls(h, cfg, l, a).1) matches Some(b) ==> (quic::tp::rfc_transport_params(b, true) matches Ok(t) && t.initial_source_connection_id == Some(
            first_scid(a),
        )),
    ensures
        !broken(h, cfg, l, a, false, c),
{
}

#[verifier::spinoff_prover]
proof fn lemma_quic_calm(r: Run, n: nat, c: u64)
    requires
        within(r, n),
        calm_run(r),
    ensures
        !broken(hist(r), r.cfg, life(r), upto(r, n), false, c),
{
    lemma_opened(r, n);
    lemma_none_behind(r, n);
    lemma_tls(r, n);
    reveal(events_good);
    assert forall|i: int| !#[trigger] act_broken(hist(r), r.cfg, upto(r, n), i, c) by {
        lemma_act_calm(r, n, i, c);
    }
    if n >= 1 {
        assert(upto(r, n)[0] == act(r, 0));
    }
    lemma_unbroken(hist(r), r.cfg, life(r), upto(r, n), c);
}

/// The connection is not ending until the client's close is opened.
pub proof fn lemma_calm(r: Run, n: nat)
    requires
        n <= 16,
        within(r, n),
        calm_run(r),
    ensures
        !ending(hist(r), r.cfg, life(r), upto(r, n)),
        !must_close(hist(r), r.cfg, life(r), upto(r, n)),
{
    lemma_still_open(r, n);
    lemma_unspent(r, n);
    if must_close(hist(r), r.cfg, life(r), upto(r, n)) {
        let _ = crate::critic::closes::lemma_must_broken(hist(r), r.cfg, life(r), upto(r, n));
    }
    assert forall|app: bool, c: u64| !#[trigger] broken(hist(r), r.cfg, life(r), upto(r, n), app, c) by {
        if app {
            lemma_h3_calm(r, n, c);
        } else {
            lemma_quic_calm(r, n, c);
        }
    }
}

} // verus!
