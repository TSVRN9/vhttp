//! The conjuncts of `master::accounts_proved` that blind.rs leaves read nothing of loss recovery's acts either: why the server closed and that
//! an error ends a connection (D1, D2), which keys were in use (B4, B5), whose the tokens and IDs are, the GOAWAYs, and what is left of a packet
//! taken (`rested::acts_rested`). A place in one life has a place in the other with the same acts before it, once stripped (`lemma_cut`).
#![allow(unused_imports)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::beside::{accounts_beside, closes_beside, dgram_beside};
use crate::blind::*;
#[cfg(verus_keep_ghost)]
use crate::heard::taken_rest;
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::rested::{act_rested, acts_rested};
use crate::strip::*;
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use h3::api_spec::h3_refused::rfc_h3_close;
#[cfg(verus_keep_ghost)]
use quic::conn::space_idx;
#[cfg(verus_keep_ghost)]
use quic::ack::ack_contains;
use quic::codes::*;
use quic::datagram::{SpecOutPacket, SpecPlain};
use quic::frame::SpecFrame;
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use tls::flight::Level;

verus! {

/// The acts `a` of `l` and `b` of `m` are the same but for loss recovery's, and the lives are the same beside their acts.
pub open spec fn alike(l: Life, m: Life, a: Seq<Act>, b: Seq<Act>) -> bool {
    &&& m == (Life { acts: m.acts, ..l })
    &&& strip(a) == strip(b)
    &&& starts(a) && starts(b)
}

// =====================================================================================================================
// Places
// =====================================================================================================================

/// The place in `b` that the first `s` acts of `a` have.
pub proof fn lemma_cut(a: Seq<Act>, b: Seq<Act>, s: int) -> (n: int)
    requires
        strip(a) == strip(b),
        0 <= s <= a.len(),
    ensures
        0 <= n <= b.len(),
        strip(b.take(n)) == strip(a.take(s)),
    decreases a.len() + b.len(),
{
    if s == a.len() {
        assert(a.take(s) =~= a && b.take(b.len() as int) =~= b);
        b.len() as int
    } else {
        let (c, d) = (a.drop_last(), b.drop_last());
        assert(c.take(s) =~= a.take(s));
        if is_rec(a.last()) {
            lemma_cut(c, b, s)
        } else {
            assert(strip(a).len() > 0);
            assert(b.len() > 0);
            let n = if is_rec(b.last()) {
                lemma_cut(a, d, s)
            } else {
                assert(strip(a).drop_last() =~= strip(c));
                assert(strip(b).drop_last() =~= strip(d));
                lemma_cut(c, d, s)
            };
            assert(d.take(n) =~= b.take(n));
            n
        }
    }
}

/// Act `i` of `m`, in `l`: what came before both is alike.
pub proof fn lemma_at(l: Life, m: Life, i: int) -> (n: int)
    requires
        same_life(l, m),
        0 <= i < m.acts.len(),
        !is_rec(m.acts[i]),
    ensures
        0 <= n < l.acts.len(),
        blank(l.acts[n]) == blank(m.acts[i]),
        alike(l, m, l.acts.take(n), m.acts.take(i)),
{
    reveal(same_life);
    lemma_place(l.acts, m.acts, i)
}

pub proof fn lemma_turn(l: Life, m: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        alike(l, m, a, b),
    ensures
        alike(m, l, b, a),
{
}

/// The folds that read none of recovery's acts.
pub proof fn lemma_folds(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        alike(l, m, a, b),
    ensures
        time_of(h, a) == time_of(h, b),
        frames_in(h, a) == frames_in(h, b),
        frames_out(h, a) == frames_out(h, b),
        last_tick(a) == last_tick(b),
        tls(h, cfg, l, a) == tls(h, cfg, m, b),
        a.len() > 0 <==> b.len() > 0,
        first_scid(a) == first_scid(b),
{
    lemma_blind(h, a);
    lemma_blind(h, b);
    lemma_blind_tls(h, cfg, l, l, a);
    lemma_blind_tls(h, cfg, m, l, b);
    lemma_strip_len(a);
    lemma_strip_len(b);
    if a.len() == 0 {
        assert(a =~= b);
    } else {
        assert(blank(a[0]) == blank(b[0]));
    }
}

// =====================================================================================================================
// What HTTP/3 read, and TLS was given
// =====================================================================================================================

pub proof fn lemma_strip_reads(a: Seq<Act>, id: u64, lv: Level)
    ensures
        h3_read(a, id) == h3_read(strip(a), id),
        read_ids(a) == read_ids(strip(a)),
        tls_fed(a, lv) == tls_fed(strip(a), lv),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_strip_reads(a.drop_last(), id, lv);
        if !is_rec(a.last()) {
            assert(strip(a).drop_last() =~= strip(a.drop_last()));
        }
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_seen(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        alike(l, m, a, b),
    ensures
        h3_seen(h, l, a) == h3_seen(h, m, b),
        forall|id: u64| h3_read(a, id) == #[trigger] h3_read(b, id),
        forall|id: u64| read_bytes(h, a, id) == #[trigger] read_bytes(h, b, id),
        left_behind(h, cfg, l, a) == left_behind(h, cfg, m, b),
{
    lemma_folds(h, cfg, l, m, a, b);
    assert forall|id: u64| h3_read(a, id) == #[trigger] h3_read(b, id) by {
        lemma_strip_reads(a, id, Level::Initial);
        lemma_strip_reads(b, id, Level::Initial);
    }
    assert forall|id: u64| read_bytes(h, a, id) == #[trigger] read_bytes(h, b, id) by {
        assert(h3_read(a, id) == h3_read(b, id));
    }
    lemma_strip_reads(a, 0, Level::Initial);
    lemma_strip_reads(b, 0, Level::Initial);
    lemma_strip_reads(a, 0, Level::Handshake);
    lemma_strip_reads(b, 0, Level::Handshake);
    let (x, y) = (h3_seen(h, l, a), h3_seen(h, m, b));
    assert(x.req =~= y.req);
    assert(x.uni =~= y.uni);
    assert(x.goaways == y.goaways);
}

// =====================================================================================================================
// Why it closed
// =====================================================================================================================

/// A packet opened in `a`, in `b`: what had come and gone before it, and with it.
pub proof fn lemma_act(h: Seq<Ev>, cfg: SpecConfig, a: Seq<Act>, b: Seq<Act>, n: int) -> (k: int)
    requires
        strip(a) == strip(b),
        starts(a) && starts(b),
        0 <= n < a.len(),
        a[n] is Opened,
    ensures
        0 <= k < b.len() && b[k] is Opened,
        frames_in(h, b.take(k)) == frames_in(h, a.take(n)),
        frames_in(h, b.take(k + 1)) == frames_in(h, a.take(n + 1)),
        frames_out(h, b.take(k)) == frames_out(h, a.take(n)),
{
    let k = lemma_place(b, a, n);
    lemma_blind(h, a.take(n));
    lemma_blind(h, b.take(k));
    assert(a.take(n + 1).drop_last() =~= a.take(n) && a.take(n + 1).last() == a[n]);
    assert(b.take(k + 1).drop_last() =~= b.take(k) && b.take(k + 1).last() == b[k]);
    assert(strip(a.take(n + 1)) == strip(b.take(k + 1)));
    lemma_blind(h, a.take(n + 1));
    lemma_blind(h, b.take(k + 1));
    k
}

proof fn lemma_act_broken(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, n: int, c: u64)
    requires
        alike(l, m, a, b),
        act_broken(h, cfg, a, n, c),
    ensures
        exists|k: int| #[trigger] act_broken(h, cfg, b, k, c),
{
    let k = lemma_act(h, cfg, a, b, n);
    lemma_folds(h, cfg, l, m, a, b);
    assert(act_broken(h, cfg, b, k, c));
}

pub proof fn lemma_act_ends(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, n: int)
    requires
        alike(l, m, a, b),
        act_ends(h, cfg, a, n),
    ensures
        exists|k: int| #[trigger] act_ends(h, cfg, b, k),
{
    let k = lemma_act(h, cfg, a, b, n);
    lemma_folds(h, cfg, l, m, a, b);
    assert(act_ends(h, cfg, b, k));
}

/// Act `i` of `a`, in `b`.
pub proof fn lemma_act_in(a: Seq<Act>, b: Seq<Act>, i: int) -> (n: int)
    requires
        strip(a) == strip(b),
        0 <= i < a.len(),
        !is_rec(a[i]),
    ensures
        0 <= n < b.len() && blank(b[n]) == blank(a[i]),
{
    lemma_place(b, a, i)
}

pub proof fn lemma_broken(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, app: bool, c: u64)
    requires
        alike(l, m, a, b),
        broken(h, cfg, l, a, app, c),
    ensures
        broken(h, cfg, m, b, app, c),
{
    lemma_folds(h, cfg, l, m, a, b);
    lemma_seen(h, cfg, l, m, a, b);
    if app {
        if exists|id: u64| h3_read(a, id).0 > 0 && #[trigger] rfc_h3_close(h3_seen(h, l, a), id, h3_read(a, id).1, c) {
            let id = choose|id: u64| h3_read(a, id).0 > 0 && #[trigger] rfc_h3_close(h3_seen(h, l, a), id, h3_read(a, id).1, c);
            assert(h3_read(a, id) == h3_read(b, id));
            assert(rfc_h3_close(h3_seen(h, m, b), id, h3_read(b, id).1, c));
        } else {
            assert(critical_closed(h, b, c)) by {
                assert forall|id: u64| read_bytes(h, a, id) == read_bytes(h, b, id) by {}
            }
        }
    } else if exists|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Refused { code, .. } && code == c) {
        let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Refused { code, .. } && code == c);
        let n = lemma_act_in(a, b, i);
        assert(b[n] is Refused);
    } else if exists|n: int| #[trigger] act_broken(h, cfg, a, n, c) {
        let n = choose|n: int| #[trigger] act_broken(h, cfg, a, n, c);
        lemma_act_broken(h, cfg, l, m, a, b, n, c);
    }
}

/// Our ID number `q`.
proof fn lemma_our_id(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, q: u64, c: Seq<u8>)
    requires
        alike(l, m, a, b),
        our_id(h, a, q, c),
    ensures
        our_id(h, b, q, c),
{
    lemma_folds(h, cfg, l, m, a, b);
    if q == 0 && exists|i: int, j: int| #![trigger a[i]->Sent_ps[j]]
        0 <= i < a.len() && a[i] is Sent && 0 <= j < a[i]->Sent_ps.len() && !(a[i]->Sent_ps[j].kind is OneRtt) && a[i]->Sent_ps[j].scid == c {
        let (i, j) = choose|i: int, j: int| #![trigger a[i]->Sent_ps[j]]
            0 <= i < a.len() && a[i] is Sent && 0 <= j < a[i]->Sent_ps.len() && !(a[i]->Sent_ps[j].kind is OneRtt) && a[i]->Sent_ps[j].scid == c;
        let n = lemma_act_in(a, b, i);
        assert(b[n]->Sent_ps[j].scid == c);
    }
}

proof fn lemma_app_may(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, c: u64)
    requires
        alike(l, m, a, b),
        app_may(h, cfg, l, a, c),
    ensures
        app_may(h, cfg, m, b, c),
{
    lemma_folds(h, cfg, l, m, a, b);
    if last_used(a) {
        let id = choose|id: u64| id % 4 == 0 && id + 4 > h3::frame::VARINT_MAX && #[trigger] h3_read(a, id) != (0nat, false);
        lemma_strip_reads(a, id, Level::Initial);
        lemma_strip_reads(b, id, Level::Initial);
        assert(h3_read(b, id) != (0nat, false));
    }
}

/// INVALID_TOKEN's reason is the token of the first datagram.
proof fn lemma_may_token(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        same_life(l, m) && l.acts.len() > 0,
        alike(l, m, a, b),
        may_close(h, cfg, l, a, false, INVALID_TOKEN),
    ensures
        may_close(h, cfg, m, b, false, INVALID_TOKEN),
{
    lemma_folds(h, cfg, l, m, a, b);
    lemma_blind_ends(h, l, m);
    crate::blind_timely::lemma_strip_shut(h, a);
    crate::blind_timely::lemma_strip_shut(h, b);
}

/// The codes that `close_known` leaves open need nothing. INVALID_TOKEN is above; of the others `may_close` reads no act of recovery's.
#[verifier::spinoff_prover]
pub proof fn lemma_may(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, app: bool, c: u64)
    requires
        alike(l, m, a, b),
        may_close_read(h, cfg, l, a, app, c),
        app || c != AEAD_LIMIT_REACHED && c != CONNECTION_ID_LIMIT_ERROR && c != INVALID_TOKEN,
    ensures
        may_close_read(h, cfg, m, b, app, c),
{
    hide(app_may);
    lemma_folds(h, cfg, l, m, a, b);
    if app {
        lemma_app_may(h, cfg, l, m, a, b, c);
    } else if c == KEY_UPDATE_ERROR {
        crate::blind_early::lemma_early(h, cfg, l, m, a, b);
        if !update_early(h, cfg, l, a) && !keys_crossed(h, cfg, l, a) {
            crate::blind_early::lemma_old_ack(a, b);
        }
    } else if c == PROTOCOL_VIOLATION && exists|i: int, j: int| #![trigger a[i]->Opened_p.frames[j]]
        0 <= i < a.len() && a[i] is Opened && 0 <= j < a[i]->Opened_p.frames.len() && (a[i]->Opened_p.frames[j] matches
            SpecFrame::RetireConnectionId(q) && (our_id(h, a, q, a[i]->Opened_p.dcid) || q == 0 && names_id(l.tp, a[i]->Opened_p.dcid))) {
        let (i, j) = choose|i: int, j: int| #![trigger a[i]->Opened_p.frames[j]]
            0 <= i < a.len() && a[i] is Opened && 0 <= j < a[i]->Opened_p.frames.len() && (a[i]->Opened_p.frames[j] matches
                SpecFrame::RetireConnectionId(q) && (our_id(h, a, q, a[i]->Opened_p.dcid) || q == 0 && names_id(l.tp, a[i]->Opened_p.dcid)));
        let n = lemma_act_in(a, b, i);
        let q = a[i]->Opened_p.frames[j]->RetireConnectionId_0;
        if our_id(h, a, q, a[i]->Opened_p.dcid) {
            lemma_our_id(h, cfg, l, m, a, b, q, a[i]->Opened_p.dcid);
        }
        assert(b[n]->Opened_p.frames[j] == a[i]->Opened_p.frames[j]);
    }
}

pub proof fn lemma_app_known(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, c: u64)
    requires
        alike(l, m, a, b),
        app_known(h, cfg, l, a, c),
    ensures
        app_known(h, cfg, m, b, c),
{
    hide(broken);
    lemma_folds(h, cfg, l, m, a, b);
    if broken(h, cfg, l, a, true, c) {
        lemma_broken(h, cfg, l, m, a, b, true, c);
    } else if may_close(h, cfg, l, a, true, c) {
        lemma_may(h, cfg, l, m, a, b, true, c);
    }
}

proof fn lemma_known_aead(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, k: PacketKind)
    requires
        alike(l, m, a, b),
        same_life(l, m),
        life_timed(h, l),
        life_timed(h, m),
        close_known(h, cfg, l, a, k, false, AEAD_LIMIT_REACHED),
    ensures
        close_known(h, cfg, m, b, k, false, AEAD_LIMIT_REACHED),
{
    hide(life_timed);
    crate::blind_early::lemma_worn(h, cfg, l, m, a, b);
    if broken(h, cfg, l, a, false, AEAD_LIMIT_REACHED) {
        lemma_broken(h, cfg, l, m, a, b, false, AEAD_LIMIT_REACHED);
    }
}

proof fn lemma_known_ids(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, k: PacketKind)
    requires
        alike(l, m, a, b),
        close_known(h, cfg, l, a, k, false, CONNECTION_ID_LIMIT_ERROR),
    ensures
        close_known(h, cfg, m, b, k, false, CONNECTION_ID_LIMIT_ERROR),
{
    lemma_folds(h, cfg, l, m, a, b);
    if broken(h, cfg, l, a, false, CONNECTION_ID_LIMIT_ERROR) {
        lemma_broken(h, cfg, l, m, a, b, false, CONNECTION_ID_LIMIT_ERROR);
    }
}

proof fn lemma_known_rest(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, k: PacketKind, c: u64)
    requires
        alike(l, m, a, b),
        same_life(l, m) && l.acts.len() > 0,
        close_known(h, cfg, l, a, k, false, c),
        c != AEAD_LIMIT_REACHED && c != CONNECTION_ID_LIMIT_ERROR,
        c == INTERNAL_ERROR ==> close_known(h, cfg, m, b, k, false, c),
    ensures
        close_known(h, cfg, m, b, k, false, c),
{
    hide(app_known);
    lemma_folds(h, cfg, l, m, a, b);
    if c == INTERNAL_ERROR {
    } else if broken(h, cfg, l, a, false, c) {
        lemma_broken(h, cfg, l, m, a, b, false, c);
    } else if may_close(h, cfg, l, a, false, c) && c == INVALID_TOKEN {
        lemma_may_token(h, cfg, l, m, a, b);
    } else if may_close(h, cfg, l, a, false, c) {
        lemma_may(h, cfg, l, m, a, b, false, c);
    } else if closed_by_them(h, a) && c == NO_ERROR {
        if was_reset(a) {
            let i = choose|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is Reset;
            let n = lemma_act_in(a, b, i);
            assert(b[n] is Reset);
        }
    } else {
        let y = choose|y: u64| #[trigger] app_known(h, cfg, l, a, y);
        lemma_app_known(h, cfg, l, m, a, b, y);
    }
}

proof fn lemma_known_app(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, k: PacketKind, c: u64)
    requires
        alike(l, m, a, b),
        close_known(h, cfg, l, a, k, true, c),
    ensures
        close_known(h, cfg, m, b, k, true, c),
{
    lemma_app_known(h, cfg, l, m, a, b, c);
}

pub proof fn lemma_known(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, k: PacketKind, app: bool, c: u64)
    requires
        alike(l, m, a, b),
        same_life(l, m),
        life_timed(h, l),
        life_timed(h, m),
        l.acts.len() > 0,
        close_known(h, cfg, l, a, k, app, c),
        !app && c == INTERNAL_ERROR ==> close_known(h, cfg, m, b, k, false, c),
    ensures
        close_known(h, cfg, m, b, k, app, c),
{
    hide(close_known);
    if app {
        lemma_known_app(h, cfg, l, m, a, b, k, c);
    } else if c == AEAD_LIMIT_REACHED {
        lemma_known_aead(h, cfg, l, m, a, b, k);
    } else if c == CONNECTION_ID_LIMIT_ERROR {
        lemma_known_ids(h, cfg, l, m, a, b, k);
    } else {
        lemma_known_rest(h, cfg, l, m, a, b, k, c);
    }
}

proof fn lemma_rest_closes(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life)
    requires
        same_life(l, m),
        life_timed(h, l),
        life_timed(h, m),
        closes_beside(h, cfg, l, m),
        forall|i: int| 0 <= i < m.acts.len() ==> #[trigger] crate::tabled::internal_known(h, cfg, m, m.acts, i),
    ensures
        closes_known(h, cfg, m),
{
    hide(close_known);
    assert forall|i: int| 0 <= i < m.acts.len() implies ((#[trigger] m.acts[i]) matches Act::Sent { ps, .. } ==> dgram_closes(
        h, cfg, m, m.acts.take(i), ps)) by {
        if let Act::Sent { at, ps, gens } = m.acts[i] {
            let n = lemma_at(l, m, i);
            let (a, b) = (l.acts.take(n), m.acts.take(i));
            assert(l.acts[n] == m.acts[i]);
            assert(dgram_beside(h, cfg, l, m, n, ps));
            assert forall|j: int, x: int| 0 <= j < ps.len() && 0 <= x < ps[j].frames.len() implies (#[trigger] ps[j].frames[x] matches
                SpecFrame::ConnectionClose { app, error_code, frame_type, reason } ==> frame_type == 0 && reason.len() == 0 && close_known(
                h, cfg, m, b, ps[j].kind, app, error_code)) by {
                if let SpecFrame::ConnectionClose { app, error_code, frame_type, .. } = ps[j].frames[x] {
                    assert(crate::tabled::internal_known(h, cfg, m, m.acts, i));
                    // (the one ground that the plain life may lack is a close of INTERNAL_ERROR, which `internal_known` has of `m`)
                    if close_known(h, cfg, l, a, ps[j].kind, app, error_code) {
                        lemma_known(h, cfg, l, m, a, b, ps[j].kind, app, error_code);
                    }
                }
            }
        }
    }
}

/// What must end the one must end the other.
pub proof fn lemma_must(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        alike(l, m, a, b),
        must_end(h, cfg, l, a),
    ensures
        must_end(h, cfg, m, b),
{
    lemma_folds(h, cfg, l, m, a, b);
    lemma_seen(h, cfg, l, m, a, b);
    if exists|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is Refused {
        let i = choose|i: int| 0 <= i < a.len() && (#[trigger] a[i]) is Refused;
        let n = lemma_act_in(a, b, i);
        assert(b[n] is Refused);
    } else if exists|n: int| #[trigger] act_ends(h, cfg, a, n) {
        let n = choose|n: int| #[trigger] act_ends(h, cfg, a, n);
        lemma_act_ends(h, cfg, l, m, a, b, n);
    } else if uni_ends(h, l, a) {
        let (id, c) = choose|id: u64, c: u64| id % 4 == 2 && h3_read(a, id).0 > 0 && #[trigger] rfc_h3_close(h3_seen(h, l, a), id, h3_read(a, id).1, c);
        assert(h3_read(a, id) == h3_read(b, id));
        assert(rfc_h3_close(h3_seen(h, m, b), id, h3_read(b, id).1, c));
    } else if req_ends(h, l, a) {
        let (id, c) = choose|id: u64, c: u64| id % 4 == 0 && h3_read(a, id).0 > 0 && #[trigger] rfc_h3_close(h3_seen(h, l, a), id, h3_read(a, id).1, c)
            && request_ends(h, l, a, id);
        assert(h3_read(a, id) == h3_read(b, id));
        crate::blind_reads::lemma_heeded_same(h, l, m, a, b, id);
        assert(request_ends(h, m, b, id));
        assert(rfc_h3_close(h3_seen(h, m, b), id, h3_read(b, id).1, c));
    } else if critical_ends(h, a) {
        assert forall|id: u64| #[trigger] read_bytes(h, a, id) == read_bytes(h, b, id) by {
            assert(h3_read(a, id) == h3_read(b, id));
        }
        assert(critical_ends(h, b));
    }
}

pub(crate) proof fn lemma_rest_errors(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life)
    requires
        same_life(l, m),
        errors_end(h, cfg, l),
    ensures
        errors_end(h, cfg, m),
{
    hide(must_end);
    assert forall|i: int| 0 <= i < m.acts.len() implies ((#[trigger] m.acts[i]) matches Act::Sent { ps, .. } ==> (must_end(
        h, cfg, m, m.acts.take(i)) ==> only_closes(ps))) by {
        if m.acts[i] is Sent && must_end(h, cfg, m, m.acts.take(i)) {
            let n = lemma_at(l, m, i);
            assert(l.acts[n] == m.acts[i]);
            lemma_turn(l, m, l.acts.take(n), m.acts.take(i));
            lemma_must(h, cfg, m, l, m.acts.take(i), l.acts.take(n));
        }
    }
}

proof fn lemma_rest_theirs(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life)
    requires
        same_life(l, m),
        theirs_last(h, cfg, l),
    ensures
        theirs_last(h, cfg, m),
{
    assert forall|i: int| 0 <= i < m.acts.len() implies ((#[trigger] m.acts[i]) matches Act::Sent { ps, .. } ==> (last_close(frames_in(h, m.acts.take(i)))
        is Some ==> only_closes(ps) && after_theirs(h, cfg, m, m.acts.take(i), ps))) by {
        if let Act::Sent { ps, .. } = m.acts[i] {
            let n = lemma_at(l, m, i);
            let (a, b) = (l.acts.take(n), m.acts.take(i));
            assert(l.acts[n] == m.acts[i]);
            lemma_folds(h, cfg, l, m, a, b);
            crate::blind_gone::lemma_blind_closed(h, a);
            crate::blind_gone::lemma_blind_closed(h, b);
            lemma_turn(l, m, a, b);
            if ours_first(h, cfg, l, a, ps) {
                assert forall|j: int, x: int| 0 <= j < ps.len() && 0 <= x < ps[j].frames.len() implies (#[trigger] ps[j].frames[x] matches
                    SpecFrame::ConnectionClose { error_code, .. } ==> broke_first(h, cfg, m, b, error_code)) by {
                    if let SpecFrame::ConnectionClose { error_code, .. } = ps[j].frames[x] {
                        crate::blind_first::lemma_broke(h, cfg, l, m, a, b, error_code);
                    }
                }
            }
        }
    }
}

proof fn lemma_rest_resets(l: Life, m: Life)
    requires
        same_life(l, m),
        resets_last(l),
    ensures
        resets_last(m),
{
    assert forall|i: int| 0 <= i < m.acts.len() && (#[trigger] m.acts[i]) is Sent implies !was_reset(m.acts.take(i)) by {
        let n = lemma_at(l, m, i);
        let (a, b) = (l.acts.take(n), m.acts.take(i));
        assert(l.acts[n] is Sent);
        if was_reset(b) {
            let x = choose|x: int| 0 <= x < b.len() && (#[trigger] b[x]) is Reset;
            let y = lemma_act_in(b, a, x);
            assert(a[y] is Reset);
        }
    }
}

// =====================================================================================================================
// Which keys were in use
// =====================================================================================================================

pub proof fn lemma_strip_gens(a: Seq<Act>, k: PacketKind)
    ensures
        gen_got(a) == gen_got(strip(a)),
        gen_sent(a) == gen_sent(strip(a)),
        largest_opened(a, k) == largest_opened(strip(a), k),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_strip_gens(a.drop_last(), k);
        if !is_rec(a.last()) {
            assert(strip(a).drop_last() =~= strip(a.drop_last()));
        }
    }
}

pub proof fn lemma_gen_acked(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, g: nat)
    requires
        alike(l, m, a, b),
        gen_acked(h, a, g),
    ensures
        gen_acked(h, b, g),
{
    lemma_folds(h, cfg, l, m, a, b);
    let (i, j) = choose|i: int, j: int| #![trigger a[i]->Sent_ps[j]]
        0 <= i < a.len() && a[i] is Sent && 0 <= j < a[i]->Sent_ps.len() && a[i]->Sent_ps[j].kind is OneRtt
            && a[i]->Sent_gens[j] == g && ack_got(h, a, PacketKind::OneRtt, a[i]->Sent_ps[j].pn);
    let n = lemma_act_in(a, b, i);
    assert(b[n]->Sent_ps[j] == a[i]->Sent_ps[j]);
}

/// The packet that shows the client's key update shows it in both: `lemma_cut` has the place it was taken up at.
#[verifier::spinoff_prover]
pub proof fn lemma_authentic(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, at: int, off: nat, seen: nat, g: nat) -> (r: nat)
    requires
        alike(l, m, a, b),
        authentic(h, cfg, l, a, at, off, seen, g),
    ensures
        authentic(h, cfg, m, b, at, off, r, g),
        largest_opened(a.take(seen as int), PacketKind::OneRtt) == largest_opened(b.take(r as int), PacketKind::OneRtt),
        keys_of(h, cfg, l, a, PacketKind::OneRtt, g) == keys_of(h, cfg, m, b, PacketKind::OneRtt, g),
{
    lemma_folds(h, cfg, l, m, a, b);
    let s = lemma_cut(a, b, seen as int);
    let k = PacketKind::OneRtt;
    lemma_strip_gens(a.take(seen as int), k);
    lemma_strip_gens(b.take(s), k);
    assert(keys_of(h, cfg, l, a, k, g) == keys_of(h, cfg, m, b, k, g));
    assert(Seq::new(3, |i: int| if i == space_idx(k) { keys_of(h, cfg, l, a, k, g) } else { None }) =~= Seq::new(
        3,
        |i: int| if i == space_idx(k) { keys_of(h, cfg, m, b, k, g) } else { None },
    ));
    assert(authentic(h, cfg, m, b, at, off, s as nat, g));
    s as nat
}

proof fn lemma_gen(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, p: SpecOutPacket, g: nat)
    requires
        alike(l, m, a, b),
        gen_ok(h, cfg, l, a, p, g),
    ensures
        gen_ok(h, cfg, m, b, p, g),
{
    hide(authentic);
    if p.kind is OneRtt {
        lemma_folds(h, cfg, l, m, a, b);
        lemma_strip_gens(a, PacketKind::OneRtt);
        lemma_strip_gens(b, PacketKind::OneRtt);
        let n = gen_used(a);
        if g != n {
            if hs_complete(h, cfg, l, a) && gen_acked(h, a, n) {
                lemma_gen_acked(h, cfg, l, m, a, b, n);
            } else {
                let (at, off, seen) = choose|at: int, off: nat, seen: nat| #[trigger] authentic(h, cfg, l, a, at, off, seen, g);
                lemma_authentic(h, cfg, l, m, a, b, at, off, seen, g);
            }
        }
    }
}

pub proof fn lemma_discarded(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, k: PacketKind)
    requires
        alike(l, m, a, b),
        discarded(h, cfg, l, a, k),
    ensures
        discarded(h, cfg, m, b, k),
{
    lemma_folds(h, cfg, l, m, a, b);
    if k is Initial {
        let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { p, .. } && p.kind is Handshake);
        let n = lemma_act_in(a, b, i);
        assert(b[n] is Opened);
    }
}

proof fn lemma_sealed(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, at: int, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        alike(l, m, a, b),
        sealed_ok(h, cfg, l, a, at, ps, gens),
        wired_ok(h, cfg, m, b, at, ps, gens),
    ensures
        sealed_ok(h, cfg, m, b, at, ps, gens),
{
    hide(wired_ok);
    lemma_folds(h, cfg, l, m, a, b);
    assert forall|j: int| 0 <= j < ps.len() implies !space_done(h, cfg, m, b, (#[trigger] ps[j]).kind) by {
        if discarded(h, cfg, m, b, ps[j].kind) {
            lemma_turn(l, m, a, b);
            lemma_discarded(h, cfg, m, l, b, a, ps[j].kind);
        }
    }
    assert(gens_led(h, cfg, m, b, ps, gens)) by {
        lemma_gens(h, cfg, l, m, a, b, ps, gens);
    }
}

proof fn lemma_gens(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, ps: Seq<SpecOutPacket>, gens: Seq<nat>)
    requires
        alike(l, m, a, b),
        gens_led(h, cfg, l, a, ps, gens),
    ensures
        gens_led(h, cfg, m, b, ps, gens),
{
    hide(gen_ok);
    assert forall|j: int| 0 <= j < ps.len() implies gen_ok(h, cfg, m, b, #[trigger] ps[j], gens[j]) by {
        assert(gen_ok(h, cfg, l, a, ps[j], gens[j]));
        lemma_gen(h, cfg, l, m, a, b, ps[j], gens[j]);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_rest_sealed(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life)
    requires
        same_life(l, m),
        dgrams_sealed(h, cfg, l),
        dgrams_wired(h, cfg, m),
    ensures
        dgrams_sealed(h, cfg, m),
{
    hide(sealed_ok);
    hide(wired_ok);
    assert forall|i: int| 0 <= i < m.acts.len() implies ((#[trigger] m.acts[i]) matches Act::Sent { at, ps, gens } ==> sealed_ok(
        h, cfg, m, m.acts.take(i), at, ps, gens)) by {
        if let Act::Sent { at, ps, gens } = m.acts[i] {
            let n = lemma_at(l, m, i);
            assert(l.acts[n] == m.acts[i]);
            lemma_sealed(h, cfg, l, m, l.acts.take(n), m.acts.take(i), at, ps, gens);
        }
    }
}

// =====================================================================================================================
// Its tokens and IDs, its GOAWAYs, and the packets it took
// =====================================================================================================================

proof fn lemma_rest_ids(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life)
    requires
        same_life(l, m),
        tokens_ok(h, cfg, l),
        ids_drawn_for(h, l),
    ensures
        tokens_ok(h, cfg, m),
        ids_drawn_for(h, m),
{
    assert(alike(l, m, l.acts, m.acts)) by {
        reveal(same_life);
    }
    lemma_folds(h, cfg, l, m, l.acts, m.acts);
    assert forall|cid: Seq<u8>, x: Seq<u8>| #[trigger] token_given(h, m, cid, x) implies token_given(h, l, cid, x) by {}
    assert forall|q: u64, c: Seq<u8>| #[trigger] id_given(h, m, q, c) implies id_given(h, l, q, c) by {}
}

proof fn lemma_rest_goaways(h: Seq<Ev>, l: Life, m: Life)
    requires
        same_life(l, m),
        goaways_ok(h, l),
    ensures
        goaways_ok(h, m),
{
    assert(l.out == m.out && strip(l.acts) == strip(m.acts) && starts(l.acts) && starts(m.acts)) by {
        reveal(same_life);
    }
    assert forall|id: u64| #[trigger] read_before_stop(h, m.acts, id) implies read_before_stop(h, l.acts, id) by {
        let n = choose|n: int| 0 <= n <= m.acts.len() && (last_tick(#[trigger] m.acts.take(n)) matches Some(t) && !stopped(h, t))
            && h3_read(m.acts.take(n), id).0 > 0;
        let k = lemma_cut(m.acts, l.acts, n);
        let (a, b) = (l.acts.take(k), m.acts.take(n));
        lemma_blind(h, a);
        lemma_blind(h, b);
        lemma_strip_reads(a, id, Level::Initial);
        lemma_strip_reads(b, id, Level::Initial);
        assert(last_tick(l.acts.take(k)) == last_tick(m.acts.take(n)));
    }
}

/// An ID drawn for the one is drawn for the other.
proof fn lemma_issued(h: Seq<Ev>, l: Life, m: Life, c: Seq<u8>)
    requires
        l.ids == m.ids,
        issued_id(h, l, c),
    ensures
        issued_id(h, m, c),
{
    let n = choose|n: u64| #[trigger] l.ids.contains_key(n) && id_made_at(h, c, l.ids[n]);
    assert(m.ids.contains_key(n));
}

proof fn lemma_taken(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, at: int, gen: nat, p: SpecPlain)
    requires
        alike(l, m, a, b),
        taken_rest(h, l, a, at, gen, p),
    ensures
        taken_rest(h, m, b, at, gen, p),
{
    lemma_folds(h, cfg, l, m, a, b);
    if p.dcid != l.odcid {
        lemma_issued(h, l, m, p.dcid);
    }
    if p.kind is OneRtt {
        assert forall|i: int| 0 <= i < b.len() implies ((#[trigger] b[i]) matches Act::Opened { gen: n, p: q, .. } ==> q.kind is OneRtt && n > gen
            ==> p.pn < q.pn) by {
            if b[i] is Opened {
                let k = lemma_act_in(b, a, i);
                assert(a[k] is Opened);
            }
        }
    }
}

proof fn lemma_rest_rested(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life)
    requires
        same_life(l, m),
        acts_rested(h, l),
    ensures
        acts_rested(h, m),
{
    hide(taken_rest);
    reveal(acts_rested);
    assert forall|i: int| 0 <= i < m.acts.len() implies act_rested(h, m, m.acts.take(i), #[trigger] m.acts[i]) by {
        let y = m.acts[i];
        if y is Opened || y is Refused {
            let n = lemma_at(l, m, i);
            let (a, b) = (l.acts.take(n), m.acts.take(i));
            assert(act_rested(h, l, a, l.acts[n]));
            match y {
                Act::Opened { at, gen, p, .. } => lemma_taken(h, cfg, l, m, a, b, at, gen, p),
                Act::Refused { at, gen, p, .. } => lemma_taken(h, cfg, l, m, a, b, at, gen, p),
                _ => {},
            }
        }
    }
}

/// `gone_known` of each life: opaque, so that a caller's context does not hold the quantifier.
#[verifier::opaque]
pub open spec fn all_gone(h: Seq<Ev>, cfg: SpecConfig, ms: Seq<Life>) -> bool {
    forall|j: int| 0 <= j < ms.len() ==> gone_known(h, cfg, #[trigger] ms[j])
}

/// All that is proved of the lives holds of them with loss recovery's acts.
pub proof fn lemma_blind_proved(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, ms: Seq<Life>)
    requires
        same_lives(ls, ms),
        accounts_beside(h, cfg, ls, ms),
        // the reasons that a connection is gone read it too (`gone_told::lemma_lift_gone_whole`)
        all_gone(h, cfg, ms),
        // RFC 9002 §2's INTERNAL_ERROR for a full table reads loss recovery's acts: it is shown of the whole lives (`tabled`)
        forall|j: int, i: int| 0 <= j < ms.len() && 0 <= i < ms[j].acts.len() ==> #[trigger] crate::tabled::internal_known(h, cfg, ms[j], ms[j].acts, i),
        crate::blind_recv::all_recv_moved(h, cfg, ls, ms),
    ensures
        accounts_proved(h, cfg, ms),
{
    reveal(all_gone);
    lemma_blind_accounts(h, cfg, ls, ms);
    assert(ls.len() == ms.len() && forall|j: int| 0 <= j < ls.len() ==> same_life(#[trigger] ls[j], ms[j])) by {
        reveal(same_lives);
    }
    assert forall|j: int| 0 <= j < ms.len() implies closes_known(h, cfg, #[trigger] ms[j]) && errors_end(h, cfg, ms[j]) && dgrams_sealed(
        h, cfg, ms[j]) && tokens_ok(h, cfg, ms[j]) && ids_drawn_for(h, ms[j]) && goaways_ok(h, ms[j]) && acts_rested(
        h, ms[j]) && crate::client_reset::acts_reset(h, cfg, ms[j]) && crate::spent::dgrams_unspent(h, cfg, ms[j]) && closes_first(h, cfg, ms[j]) && theirs_last(h, cfg, ms[j]) && resets_last(ms[j]) && gone_known(h, cfg, ms[j]) by {
        let (l, m) = (ls[j], ms[j]);
        assert(closes_beside(h, cfg, l, m) && tokens_ok(h, cfg, l) && goaways_ok(h, l) && acts_rested(h, l) && theirs_last(h, cfg, l) && resets_last(l));
        lemma_rest_theirs(h, cfg, l, m);
        lemma_rest_resets(l, m);
        assert(life_timed(h, l) && life_timed(h, m));
        crate::blind_early::lemma_rest_reset(h, cfg, l, m);
        crate::blind_early::lemma_rest_unspent(h, cfg, l, m);
        crate::blind_first::lemma_rest_first(h, cfg, l, m);
        lemma_rest_closes(h, cfg, l, m);
        lemma_rest_errors(h, cfg, l, m);
        assert(dgrams_wired(h, cfg, m));
        lemma_rest_sealed(h, cfg, l, m);
        lemma_rest_ids(h, cfg, l, m);
        lemma_rest_goaways(h, l, m);
        lemma_rest_rested(h, cfg, l, m);
    }
    assert forall|j: int| 0 <= j < ms.len() implies crate::client_reset::acts_reset(h, cfg, #[trigger] ms[j]) && crate::spent::dgrams_unspent(h, cfg, ms[j]) && dgrams_spun(ms[j]) by {
        let (l, m) = (ls[j], ms[j]);
        assert(crate::client_reset::acts_reset_beside(h, cfg, l, m) && crate::spent::dgrams_unspent(h, cfg, l) && dgrams_spun(l));
        crate::blind_early::lemma_rest_reset(h, cfg, l, m);
        crate::blind_early::lemma_rest_unspent(h, cfg, l, m);
        crate::blind_early::lemma_rest_spun(l, m);
    }
    assert forall|j: int| 0 <= j < ms.len() implies resets_unreplied(#[trigger] ms[j]) by {
        assert(resets_unreplied(ls[j]));
        crate::blind_early::lemma_rest_unreplied(ls[j], ms[j]);
    }
    assert forall|j: int| 0 <= j < ms.len() implies stays_home(h, #[trigger] ms[j]) by {
        assert(stays_home(h, ls[j]));
        lemma_blind_home(h, cfg, ls[j], ms[j]);
    }
    assert forall|j: int| 0 <= j < ms.len() implies refused_live(h, cfg, #[trigger] ms[j]) by {
        assert(refused_live(h, cfg, ls[j]));
        crate::blind_timely::lemma_rest_refused(h, cfg, ls[j], ms[j]);
    }
    assert forall|j: int| 0 <= j < ms.len() implies closes_first(h, cfg, #[trigger] ms[j]) && closes_timely(h, cfg, ms[j]) by {
        assert(closes_first(h, cfg, ls[j]) && closes_timely(h, cfg, ls[j]));
        crate::blind_first::lemma_rest_first(h, cfg, ls[j], ms[j]);
        crate::blind_timely::lemma_rest_timely(h, cfg, ls[j], ms[j]);
    }
}

} // verus!
