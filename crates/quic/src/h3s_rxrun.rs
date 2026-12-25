//! Master clause A1, received bytes, from `accept` to now: on every stream of an open connection, HTTP/3 has read the
//! first bytes the STREAM frames taken since `accept` carry, in order (`lemma_run_read`), and reads on from where it was
//! (`lemma_read_on`).
#![allow(unused_imports)]
use vstd::prelude::*;

use crate::api_spec::conn_rx::*;
use crate::api_spec::conn_view::SpecConn;
use crate::api_spec::h3s_view::SpecH3Server;
use crate::frame::SpecFrame;
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use crate::h3s_rxall::*;
#[cfg(verus_keep_ghost)]
use crate::reassembly::{lemma_contiguous_exists, lemma_contiguous_mono, lemma_received_push, rfc_contiguous, rfc_prefix,
    rfc_received};
#[cfg(verus_keep_ghost)]
use crate::recv_stream::{data_of, ends_stream, event_views, lemma_data_of_add, lemma_recv_inv, recv_event_ok};
use crate::recv_stream::SpecStreamEvent;
#[cfg(verus_keep_ghost)]
use crate::streams::{chunks_in, fin_in, part_took, rx_of};

verus! {

/// Pieces received later change none of the bytes received before them.
pub proof fn lemma_received_later(a: Seq<(nat, Seq<u8>)>, b: Seq<(nat, Seq<u8>)>)
    requires
        a.is_prefix_of(b),
    ensures
        forall|k: nat| #[trigger] rfc_received(a).contains_key(k) ==> rfc_received(b).contains_key(k) && rfc_received(b)[k]
            == rfc_received(a)[k],
        rfc_contiguous(rfc_received(a)) <= rfc_contiguous(rfc_received(b)),
    decreases b.len(),
{
    if b.len() == a.len() {
        assert(a =~= b);
    } else {
        let c = b.drop_last();
        assert(a.is_prefix_of(c));
        lemma_received_later(a, c);
        assert(b =~= c.push((b.last().0, b.last().1)));
        lemma_received_push(c, b.last().0, b.last().1);
        assert forall|k: nat| #[trigger] rfc_received(a).contains_key(k) implies rfc_received(b).contains_key(k)
            && rfc_received(b)[k] == rfc_received(a)[k] by {
            assert(rfc_received(c).contains_key(k));
        }
    }
    lemma_contiguous_mono(rfc_received(a), rfc_received(b));
}

/// The first `n` bytes of `a`'s pieces are those of `b`'s, which came later.
pub proof fn lemma_prefix_later(a: Seq<(nat, Seq<u8>)>, b: Seq<(nat, Seq<u8>)>, n: nat)
    requires
        a.is_prefix_of(b),
        n <= rfc_contiguous(rfc_received(a)),
    ensures
        n <= rfc_contiguous(rfc_received(b)),
        rfc_prefix(rfc_received(a), n) == rfc_prefix(rfc_received(b), n),
{
    lemma_received_later(a, b);
    let (ma, mb) = (rfc_received(a), rfc_received(b));
    lemma_contiguous_exists(ma);
    assert forall|i: int| 0 <= i < n implies #[trigger] ma[i as nat] == mb[i as nat] by {
        assert(ma.contains_key(i as nat));
    }
    assert(rfc_prefix(ma, n) =~= rfc_prefix(mb, n));
}

//= https://www.rfc-editor.org/rfc/rfc9000#section-2.2
//# Endpoints MUST be able to deliver stream data to an application as an
//# ordered byte stream.
/// `c0` had no streams (`accept`), and the connection has since taken the frames `fs` and is open. Then the bytes HTTP/3
/// read of stream `x` are the first `n` that `fs`'s STREAM frames carry for it, in order, and an end read is one a FIN of
/// `fs` gives at `n` bytes.
pub proof fn lemma_run_read(c0: SpecConn, v: SpecH3Server, fs: Seq<SpecFrame>, x: u64)
    requires
        c0.streams.streams is None,
        conn_rx_run(c0, v.conn, fs),
        v.conn.v_phase_spec() is Open,
        h3s_rx_ok(v),
        !v.h3.v_closed(),
    ensures
        ({
            let m = rfc_received(chunks_in(fs, x));
            let (n, fin) = h3s_read(v, x);
            let b = rfc_prefix(m, n);
            &&& n <= rfc_contiguous(m)
            &&& fin ==> fin_in(fs, x, n)
            &&& v.conn.streams.streams is Some ==> {
                &&& x % 4 == 0 && v.h3.v_req_receiving(x) ==> v.h3.v_req_hist(x).0 == b
                &&& x % 4 == 0 && v.h3.v_req_known(x) && v.h3.v_req_state(x)->0.head ==> v.h3.v_req_hist(x).0.is_prefix_of(b)
                &&& x % 4 == 2 && v.h3.v_uni_known(x) ==> v.h3.v_uni_hist(x).0 == b
            }
        }),
{
    assert(rx_run_one(c0, v.conn, fs, x)) by {
        reveal(conn_rx_run);
    }
    lemma_fresh_part(x);
    lemma_contiguous_exists(rfc_received(chunks_in(fs, x)));
    if v.conn.streams.streams is Some {
        lemma_read_prefix(v, x);
        let r = conn_rx(v.conn, x);
        let all = chunks_in(fs, x);
        assert(conn_rx(c0, x).ins + all =~= all);
        lemma_prefix_later(r.ins, all, h3s_read(v, x).0);
    }
}

/// Over calls that read nothing, what HTTP/3 has read of a stream is the same.
pub proof fn lemma_read_same(o: SpecH3Server, v: SpecH3Server, x: u64)
    requires
        conn_rx_run(o.conn, v.conn, Seq::empty()),
        conn_read_still(o.conn, v.conn),
        v.conn.v_phase_spec() is Open,
        h3s_rx_ok(o),
        h3s_rx_ok(v),
        !o.h3.v_closed(),
        !v.h3.v_closed(),
    ensures
        h3s_read(v, x) == h3s_read(o, x),
{
    reveal(conn_rx_run);
    reveal(conn_read_still);
    reveal(h3s_rx_ok);
    let e = Seq::<SpecStreamEvent>::empty();
    assert(rx_of(e, x) =~= e);
    assert(still_one(o.conn, v.conn, x));
    assert(rx_run_one(o.conn, v.conn, Seq::empty(), x));
    if let Some(s1) = v.conn.streams.streams {
        assert(conn_read(v.conn, x) == rx_fed(v.conn, s1, e, x));
        assert(h3s_read_on(v, s1, x));
        if let Some(s0) = o.conn.streams.streams {
            assert(h3s_read_on(o, s0, x));
            assert(conn_read(o.conn, x) == rx_fed(o.conn, s0, e, x));
        } else {
            lemma_fresh_part(x);
            assert(conn_read(o.conn, x).len() == 0);
        }
    }
}

/// What HTTP/3 has read of a stream, it has still read after more calls; of a stream read to its end, no more is read.
pub proof fn lemma_read_on(o: SpecH3Server, v: SpecH3Server, fs: Seq<SpecFrame>, x: u64)
    requires
        conn_rx_run(o.conn, v.conn, fs),
        v.conn.v_phase_spec() is Open,
        h3s_rx_ok(o),
        h3s_rx_ok(v),
        !o.h3.v_closed(),
        !v.h3.v_closed(),
    ensures
        h3s_read(o, x).0 <= h3s_read(v, x).0,
        h3s_read(o, x).1 ==> h3s_read(v, x) == h3s_read(o, x),
{
    reveal(conn_rx_run);
    reveal(h3s_rx_ok);
    assert(rx_run_one(o.conn, v.conn, fs, x));
    if let Some(s0) = o.conn.streams.streams {
        assert(part_took(conn_rx(o.conn, x), conn_rx(v.conn, x), fs, x));
        let e = Seq::<SpecStreamEvent>::empty();
        assert(rx_of(e, x) =~= e);
        assert(h3s_read_on(o, s0, x));
        let a = conn_read(o.conn, x);
        assert(a == rx_fed(o.conn, s0, e, x));
        let s1 = v.conn.streams.streams->0;
        assert(h3s_read_on(v, s1, x));
        let b = conn_read(v.conn, x);
        assert(b == rx_fed(v.conn, s1, e, x));
        assert(b =~= a + b.skip(a.len() as int));
        lemma_data_of_add(a, b.skip(a.len() as int));
        if rx_over(a) {
            lemma_recv_inv(x, s1.rx_window(x), s1.rx_trace(x));
            let k = a.len() - 1;
            assert(s1.rx_spec(x).events[k] == b[k] && b[k] == a[k]);
            assert(recv_event_ok(s1.rx_spec(x).events[k], x, k == s1.rx_spec(x).events.len() - 1));
            assert(b =~= a);
        }
    }
}

} // verus!
