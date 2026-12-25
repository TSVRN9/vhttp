//! An open connection has heard no error on the client's unidirectional streams: the bytes read of each, its FIN and the streams the
//! others opened are none that RFC 9114 or RFC 9204 ends a connection for (`rfc_uni_stream`), or h3 had closed (`uni_said`,
//! `h3_seen_ok`). The master theorem says so of the server's lives (D2, crates/shell closed_h3.rs).
use vstd::prelude::*;

use crate::api_spec::h3s_closes::{heard_opened, heard_seen};
use crate::api_spec::h3s_view::SpecH3Server;
use crate::h3_server_api::h3s_held_ok;
use crate::h3s_fed::*;
use crate::h3s_heard::*;
use crate::h3s_rxall::*;
use h3::api_spec::h3_refused::{h3_seen_ok, lemma_uni_seen_own, seen_has};
use h3::conn::critical;
use h3::uni::{kind_of_bytes, rfc_uni_stream, UniKind};

verus! {

/// What was read of the unidirectional stream `x` is no error.
pub open spec fn uni_fine(v: SpecH3Server, x: u64) -> bool {
    rfc_uni_stream(v.v_heard(x), h3s_read(v, x).1, heard_seen(v.heard, x)).1 is None
}

/// A stream of no critical kind that is no push stream has no error, ended or not.
proof fn lemma_plain_fine(b: Seq<u8>)
    requires
        !critical(kind_of_bytes(b)),
        !uni_push(b),
    ensures
        forall|fin: bool, s: h3::uni::SeenUni| (#[trigger] rfc_uni_stream(b, fin, s)).1 is None,
{
}

/// The critical stream `x` is the only one of its type.
proof fn lemma_only_one(v: SpecH3Server, x: u64)
    requires
        h3_seen_ok(v.h3),
        uni_said(v.h3, v.heard),
        !v.h3.v_closed(),
        x % 4 == 2,
        v.h3.v_uni_known(x),
        critical(kind_of_bytes(v.v_heard(x))),
    ensures
        !seen_has(heard_seen(v.heard, x), kind_of_bytes(v.v_heard(x))),
        !seen_has(v.h3.v_uni_hist(x).1, kind_of_bytes(v.v_heard(x))),
        v.h3.v_uni_hist(x).0 == v.v_heard(x),
{
    reveal(h3_seen_ok);
    reveal(uni_said);
    let k = kind_of_bytes(v.v_heard(x));
    assert(uni_one(v.h3, (v.heard)(x), x));
    if heard_opened(v.heard, x, k) {
        let y = choose|y: u64| y != x && y % 4 == 2 && kind_of_bytes(#[trigger] (v.heard)(y)) == k;
        assert(uni_one(v.h3, (v.heard)(y), y));
        assert(v.h3.v_uni_known(y) && v.h3.v_uni_known(x));
    }
}

/// `uni_fine` of every one, while the connection is open.
pub proof fn lemma_uni_fine(v: SpecH3Server, x: u64)
    requires
        h3s_held_ok(v),
        v.conn.v_phase_spec() is Open,
        x % 4 == 2,
    ensures
        uni_fine(v, x),
{
    hide(rfc_uni_stream);
    let b = v.v_heard(x);
    reveal(h3s_rx_ok);
    assert(uni_one(v.h3, b, x)) by {
        reveal(uni_said);
        assert(uni_one(v.h3, (v.heard)(x), x));
    }
    if v.h3.v_uni_known(x) && critical(kind_of_bytes(b)) {
        lemma_only_one(v, x);
        let own = v.h3.v_uni_hist(x).1;
        lemma_uni_seen_own(b, false, own, heard_seen(v.heard, x));
        if let Some(s) = v.conn.streams.streams {
            assert(h3s_read_on(v, s, x));
        }
    } else {
        if uni_push(b) {
            lemma_push_err(b, false, v.h3.v_uni_hist(x).1);
        }
        lemma_plain_fine(b);
    }
}

} // verus!
