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
    calm_run(r) && !r.short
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
        reveal_with_fuel(stream_chunks, 8);
        assert(g.drop_last().len() == g.len() - 1);
        lemma_one_chunk(r.req);
        let e = Seq::<(nat, Seq<u8>)>::empty();
        assert(stream_chunks(g, 0) =~= e.push((0nat, r.req)));
        assert(g[4].f == c_get(r).frames[1]);
    }
}

pub proof fn lemma_read(r: Run, n: nat)
    requires
        within(r, n),
        roomy_run(r),
    ensures
        forall|id: u64| #[trigger] h3_read(upto(r, n), id) == if n >= 10 && id == 0 { (r.req.len(), true) } else { (0, false) },
        n >= 10 ==> read_bytes(hist(r), upto(r, n), 0) == r.req,
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_upto(r, m);
        lemma_read(r, m);
        lemma_each(m as int);
        assert forall|id: u64| #[trigger] h3_read(upto(r, n), id) == if n >= 10 && id == 0 { (r.req.len(), true) } else { (0nat, false) } by {
            assert(h3_read(upto(r, m), id) == if m >= 10 && id == 0 { (r.req.len(), true) } else { (0nat, false) });
        }
    }
    lemma_req_bytes(r, n);
    assert(r.req.take(r.req.len() as int) =~= r.req);
}

proof fn lemma_read_ids(r: Run, n: nat)
    requires
        within(r, n),
    ensures
        read_ids(upto(r, n)).contains(0) == (n >= 10),
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_upto(r, m);
        lemma_read_ids(r, m);
        lemma_each(m as int);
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
        assert(i == 0 || i == 1 || i == 2 || i == 3 || i == 4 || i == 5 || i == 6);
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
    }
    assert forall|id: u64| h3_read(upto(r, n), id).0 > 0 implies !#[trigger] h3::api_spec::h3_refused::rfc_h3_close(
        t,
        id,
        h3_read(upto(r, n), id).1,
        c,
    ) by {
        assert(id == 0);
    }
}

proof fn lemma_no_streams(fs: Seq<Fr>)
    requires
        forall|i: int| 0 <= i < fs.len() ==> !((#[trigger] fs[i]).f is Stream) && !(fs[i].f is ResetStream),
    ensures
        high(fs, 0) == 0,
        high_all(fs) == 0,
    decreases fs.len(),
{
    if fs.len() > 0 {
        assert(fs.last() == fs[fs.len() - 1]);
        assert forall|i: int| 0 <= i < fs.drop_last().len() implies !((#[trigger] fs.drop_last()[i]).f is Stream) && !(fs.drop_last()[i].f is ResetStream) by {
            assert(fs.drop_last()[i] == fs[i]);
        }
        lemma_no_streams(fs.drop_last());
    }
}

/// What was received before the request holds no stream data.
pub proof fn lemma_no_data(r: Run)
    requires
        roomy_run(r),
    ensures
        high(got(r, 8).push(got(r, 12)[3]), 0) == 0,
        high_all(got(r, 8).push(got(r, 12)[3])) == 0,
{
    let g = got(r, 8).push(got(r, 12)[3]);
    assert forall|i: int| 0 <= i < g.len() implies !((#[trigger] g[i]).f is Stream) && !(g[i].f is ResetStream) by {
        assert(i == 0 || i == 1 || i == 2 || i == 3);
    }
    lemma_no_streams(g);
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
        assert forall|i: int| 0 <= i < g.len() implies !((#[trigger] g[i]).f is Stream) && !(g[i].f is ResetStream) by {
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
                assert(s[3].k is OneRtt && s[3].pn == 0);
            } else if i == 8 && j == 4 {
                assert(all.take(4) =~= got(r, 8).push(got(r, 12)[3]));
                lemma_req_fine(r, no_id, c);
            } else if i == 12 && j == 5 {
                assert(s[5].k is OneRtt && s[5].pn == 1);
            } else {
                assert(i == 0 && j == 0 || i == 4 && j == 2 || i == 12 && j == 6);
            }
        }
    }
}

proof fn lemma_quic_calm(r: Run, n: nat, c: u64)
    requires
        within(r, n),
        calm_run(r),
    ensures
        !broken(hist(r), r.cfg, life(r), upto(r, n), false, c),
{
    lemma_opened(r, n);
    lemma_tls(r, n);
    reveal(events_good);
    assert forall|i: int| !#[trigger] act_broken(hist(r), r.cfg, upto(r, n), i, c) by {
        lemma_act_calm(r, n, i, c);
    }
    if n >= 1 {
        assert(upto(r, n)[0] == act(r, 0));
    }
}

/// The connection is not ending until the client's close is opened.
pub proof fn lemma_calm(r: Run, n: nat)
    requires
        n <= 12,
        within(r, n),
        calm_run(r),
    ensures
        !ending(hist(r), r.cfg, life(r), upto(r, n)),
        !must_close(hist(r), r.cfg, life(r), upto(r, n)),
{
    lemma_still_open(r, n);
    lemma_unspent(r, n);
    assert forall|app: bool, c: u64| !#[trigger] broken(hist(r), r.cfg, life(r), upto(r, n), app, c) by {
        if app {
            lemma_h3_calm(r, n, c);
        } else {
            lemma_quic_calm(r, n, c);
        }
    }
}

} // verus!
