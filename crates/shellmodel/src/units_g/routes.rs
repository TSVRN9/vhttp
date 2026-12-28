//! The constants, specs and small lemmas of shell's `units_g::routes` that the modules below it read.
#![allow(unused_imports)]
use vstd::prelude::*;
#[allow(unused_imports)]
use crate::units_g::needs::*;
#[allow(unused_imports)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::codes::MAX_CID_LEN;
#[allow(unused_imports)]
use quic::route::{CidUpdate, ConnId, SpecTable};
#[cfg(verus_keep_ghost)]
use quic::route::{count_of, drop_id, find_key, keys_unique, member, table_wf, MAX_CONNS, PER_CONN};
#[cfg(verus_keep_ghost)]
use quic::api::route::route_step_apply;
#[cfg(verus_keep_ghost)]
use quic::api_spec::conn_api::route_spec;
#[cfg(verus_keep_ghost)]
use quic::stateless::rfc_reset_dcid;
#[cfg(verus_keep_ghost)]
use quic::route::lemma_drop_find;
#[cfg(verus_keep_ghost)]
use quic::header::rfc_long_header;
#[cfg(verus_keep_ghost)]
use quic::conn::RAND_LEN;
#[cfg(verus_keep_ghost)]  // N11 (quic::conn::cid_route)
use quic::conn::{lemma_fold_empty, lemma_fold_push, lemma_fresh_intro, lemma_valid_at, log_fresh, route_fold};
#[cfg(verus_keep_ghost)]
use quictls::api::polled_out;
#[allow(unused_imports)]
use quictls::api_spec::qs_view::SpecQuicServer;
#[allow(unused_imports)]
#[cfg(verus_keep_ghost)]
use crate::io::{rand_of};
#[allow(unused_imports)]
use crate::io::{RAND_POOL};

verus! {

/// A pushed entry is found only where no earlier one is.
pub proof fn lemma_find_push(s: Seq<(Seq<u8>, ConnId)>, e: (Seq<u8>, ConnId), k: Seq<u8>)
    ensures
        find_key(s.push(e), k) == if find_key(s, k) is Some {
            find_key(s, k)
        } else if e.0 == k {
            Some(e.1)
        } else {
            None
        },
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_find_push(s.skip(1), e, k);
        assert(s.push(e).skip(1) =~= s.skip(1).push(e));
        assert(s.push(e)[0] == s[0]);
    } else {
        assert(s.push(e).skip(1) =~= Seq::<(Seq<u8>, ConnId)>::empty());
        assert(s.push(e)[0] == e);
        assert(find_key(Seq::<(Seq<u8>, ConnId)>::empty(), k) is None);
    }
}

pub proof fn lemma_member_push(s: Seq<ConnId>, e: ConnId, x: ConnId)
    ensures
        member(s.push(e), x) == (member(s, x) || x == e),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_member_push(s.skip(1), e, x);
        assert(s.push(e).skip(1) =~= s.skip(1).push(e));
        assert(s.push(e)[0] == s[0]);
    } else {
        assert(s.push(e).skip(1) =~= Seq::<ConnId>::empty());
        assert(s.push(e)[0] == e);
        assert(!member(Seq::<ConnId>::empty(), x));
    }
}

pub proof fn lemma_member_drop(s: Seq<ConnId>, c: ConnId, x: ConnId)
    ensures
        member(drop_id(s, c), x) == (member(s, x) && x != c),
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_member_drop(s.skip(1), c, x);
        if s[0] != c {
            let d = seq![s[0]] + drop_id(s.skip(1), c);
            assert(d[0] == s[0]);
            assert(d.skip(1) =~= drop_id(s.skip(1), c));
        }
    }
}

/// `member` is `contains`.
pub proof fn lemma_member_contains(s: Seq<ConnId>, x: ConnId)
    ensures
        member(s, x) == s.contains(x),
    decreases s.len(),
{
    if s.len() > 0 {
        let r = s.skip(1);
        lemma_member_contains(r, x);
        if r.contains(x) {
            let i = choose|i: int| 0 <= i < r.len() && r[i] == x;
            assert(s[i + 1] == x);
        }
        if s.contains(x) && s[0] != x {
            let i = choose|i: int| 0 <= i < s.len() && s[i] == x;
            assert(r[i - 1] == x);
        }
    }
}

/// `drop_id` keeps the ids distinct.
pub proof fn lemma_drop_nodup(s: Seq<ConnId>, c: ConnId)
    requires
        s.no_duplicates(),
    ensures
        drop_id(s, c).no_duplicates(),
    decreases s.len(),
{
    if s.len() > 0 {
        let r = s.skip(1);
        assert forall|i: int, j: int| 0 <= i < r.len() && 0 <= j < r.len() && i != j implies r[i] != r[j] by {
            assert(r[i] == s[i + 1] && r[j] == s[j + 1]);
        }
        lemma_drop_nodup(r, c);
        if s[0] != c {
            let dr = drop_id(r, c);
            let d = seq![s[0]] + dr;
            assert(!r.contains(s[0])) by {
                if r.contains(s[0]) {
                    let i = choose|i: int| 0 <= i < r.len() && r[i] == s[0];
                    assert(s[i + 1] == s[0]);
                }
            }
            lemma_member_drop(r, c, s[0]);
            lemma_member_contains(dr, s[0]);
            lemma_member_contains(r, s[0]);
            assert forall|i: int, j: int| 0 <= i < d.len() && 0 <= j < d.len() && i != j implies d[i] != d[j] by {
                if i > 0 {
                    assert(d[i] == dr[i - 1]);
                }
                if j > 0 {
                    assert(d[j] == dr[j - 1]);
                }
                if i == 0 {
                    assert(dr.contains(dr[j - 1]));
                }
                if j == 0 {
                    assert(dr.contains(dr[i - 1]));
                }
            }
            assert(drop_id(s, c) == d);
        }
    }
}

} // verus!
