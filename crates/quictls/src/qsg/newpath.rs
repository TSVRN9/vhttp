//! The datagram kept for a refeed came on a path the connection has (master clause B: an address used is one a packet came from).
use vstd::prelude::*;

#[allow(unused_imports)]
use crate::api_spec::qs_ensures::*;
#[allow(unused_imports)]
use crate::api_spec::qs_kp::*;
#[allow(unused_imports)]
use crate::api_spec::qs_step::*;
#[allow(unused_imports)]
use crate::api_spec::qs_view::*;
#[allow(unused_imports)]
use quic::datagram::PathId;
#[allow(unused_imports)]
use quic::h3s_event::AppEvent;

#[cfg(verus_keep_ghost)]
use super::feds::*;

verus! {

/// The end of a receive: what is kept, then `settle`.
#[verifier::spinoff_prover]
proof fn lemma_mid_end(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>, s1: SpecQuicServer,
    s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer, s3c: SpecQuicServer)
    requires
        receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c),
    ensures
        new.stash == stash_after(old, s3c, d, path) || new.stash is None,
        qs_ensures_settle(SpecQuicServer { stash: new.stash, ..s3c }, new, Seq::empty(), ev),
{
}

#[verifier::spinoff_prover]
proof fn lemma_kept_has(old: SpecQuicServer, d: Seq<u8>, path: PathId, new: SpecQuicServer, ev: Seq<AppEvent>, s3c: SpecQuicServer)
    requires
        new.stash == stash_after(old, s3c, d, path) || new.stash is None,
        qs_ensures_settle(SpecQuicServer { stash: new.stash, ..s3c }, new, Seq::empty(), ev),
    ensures
        new.stash is None || new.stash == old.stash || new.stash == Some((d, path)) && new.h3s.conn.paths.paths.has(path),
{
    if new.stash is Some {
        quic::api_spec::conn_vocab::unfold::lemma_unfold_v_has_path(s3c.h3s.conn, path);
        lemma_feds_settle(SpecQuicServer { stash: new.stash, ..s3c }, new, Seq::empty(), ev);
        reveal(quic::api_spec::conn_fed::conn_fed);
    }
}

/// The datagram kept is the one kept before, or this one, on a path the connection has.
#[verifier::spinoff_prover]
pub proof fn lemma_stash_held(old: SpecQuicServer, d: Seq<u8>, path: PathId, now: u64, r: SpecRand, new: SpecQuicServer, ev: Seq<AppEvent>)
    requires
        receive_step(old, d, path, now, r, new, ev),
    ensures
        new.stash is None || new.stash == old.stash || new.stash == Some((d, path)) && new.h3s.conn.paths.paths.has(path),
{
    hide(receive_mid_kp);
    reveal(receive_step);
    let (s1, s2, s2b, s3, s3c) = choose|s1: SpecQuicServer, s2: SpecQuicServer, s2b: SpecQuicServer, s3: SpecQuicServer,
        s3c: SpecQuicServer| #[trigger] receive_mid_kp(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_mid_end(old, d, path, now, r, new, ev, s1, s2, s2b, s3, s3c);
    lemma_kept_has(old, d, path, new, ev, s3c);
}

} // verus!
