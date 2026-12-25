//! blind_rest.rs for the three codes whose reasons `master::close_known` spells out: AEAD_LIMIT_REACHED (what a key sealed, and what came),
//! KEY_UPDATE_ERROR (packets that came under keys too new or too old) and CONNECTION_ID_LIMIT_ERROR. They hold of a life with loss
//! recovery's acts if they hold of it without them.
use vstd::prelude::*;

use crate::blind::*;
use crate::blind_rest::*;
use crate::master::*;
use crate::strip::*;
use crate::theorem::*;
use quic::ack::ack_contains;
use quic::api_spec::p4d::ku_close_at;
use quic::codes::*;
use quic::conn::space_idx;
use quic::datagram::SpecPlain;
use quic::frame::SpecFrame;
use quic::payload::PacketKind;

verus! {

// =====================================================================================================================
// AEAD_LIMIT_REACHED
// =====================================================================================================================

/// The packets that came for the one came for the other.
#[verifier::spinoff_prover]
proof fn lemma_for(h: Seq<Ev>, l: Life, m: Life, n: nat)
    requires
        same_life(l, m) && life_timed(h, l) && life_timed(h, m),
    ensures
        packets_for(h, l, n) == packets_for(h, m, n),
    decreases n,
{
    hide(came_for);
    hide(packets_from);
    if 0 < n <= h.len() {
        lemma_for(h, l, m, (n - 1) as nat);
        lemma_blind_came_same(h, l, m, n - 1);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_got(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, n: nat)
    requires
        same_life(l, m) && life_timed(h, l) && life_timed(h, m),
    ensures
        packets_got(h, cfg, l, n) == packets_got(h, cfg, m, n),
    decreases n,
{
    hide(names);
    hide(packets_from);
    lemma_blind_ends(h, l, m);
    lemma_flip(l, m);
    if 0 < n <= h.len() && n - 1 >= born(l) {
        lemma_got(h, cfg, l, m, (n - 1) as nat);
        if let Some(c) = dcid_of(ev_data(h[n - 1])) {
            if names(h, cfg, l, n - 1, c) {
                lemma_blind_named(h, cfg, m, l, n - 1, c);
            }
            if names(h, cfg, m, n - 1, c) {
                lemma_blind_named(h, cfg, l, m, n - 1, c);
            }
        }
    }
}

proof fn lemma_strip_count(a: Seq<Act>)
    ensures
        packets_opened(a) == packets_opened(strip(a)),
    decreases a.len(),
{
    if a.len() > 0 {
        lemma_strip_count(a.drop_last());
        if !is_rec(a.last()) {
            assert(strip(a).drop_last() =~= strip(a.drop_last()));
        }
    }
}

#[verifier::spinoff_prover]
proof fn lemma_aead(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        same_life(l, m) && life_timed(h, l) && life_timed(h, m),
        alike(l, m, a, b),
        may_close(h, cfg, l, a, false, AEAD_LIMIT_REACHED) || keys_worn(h, l, a),
    ensures
        may_close(h, cfg, m, b, false, AEAD_LIMIT_REACHED) || keys_worn(h, m, b),
{
    lemma_folds(h, cfg, l, m, a, b);
    lemma_for(h, l, m, turn_end(h, a));
    lemma_got(h, cfg, l, m, turn_end(h, a));
    lemma_strip_count(a);
    lemma_strip_count(b);
    let k = PacketKind::OneRtt;
    lemma_strip_gens(a, k);
    lemma_strip_gens(b, k);
    assert forall|g: nat| #[trigger] sealed(b, k, g) == sealed(a, k, g) by {
        lemma_blind_sealing(h, a, k, g);
        lemma_blind_sealing(h, b, k, g);
    }
    if keys_worn(h, l, a) {
        if exists|g: nat| #[trigger] sealed(a, k, g) >= ku_close_at() {
            let g = choose|g: nat| #[trigger] sealed(a, k, g) >= ku_close_at();
            assert(sealed(b, k, g) >= ku_close_at());
        }
    } else if gen_acked(h, b, gen_sent(b)) {
        lemma_turn(l, m, a, b);
        lemma_gen_acked(h, cfg, m, l, b, a, gen_sent(b));
    }
}

// =====================================================================================================================
// KEY_UPDATE_ERROR
// =====================================================================================================================

/// The same bytes open alike.
#[verifier::spinoff_prover]
proof fn lemma_unprotected(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, d: Seq<u8>, off: nat, g: nat, lg: Option<u64>)
    requires
        alike(l, m, a, b),
    ensures
        unprotected(h, cfg, l, a, d, off, PacketKind::OneRtt, g, lg) == unprotected(h, cfg, m, b, d, off, PacketKind::OneRtt, g, lg),
        keys_of(h, cfg, l, a, PacketKind::OneRtt, g) == keys_of(h, cfg, m, b, PacketKind::OneRtt, g),
{
    let k = PacketKind::OneRtt;
    lemma_folds(h, cfg, l, m, a, b);
    assert(keys_of(h, cfg, l, a, k, g) == keys_of(h, cfg, m, b, k, g));
    assert(Seq::new(3, |i: int| if i == space_idx(k) { keys_of(h, cfg, l, a, k, g) } else { None }) =~= Seq::new(
        3,
        |i: int| if i == space_idx(k) { keys_of(h, cfg, m, b, k, g) } else { None },
    ));
}

#[verifier::spinoff_prover]
proof fn lemma_came(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, at: int, g: nat, pn: u64)
    requires
        alike(l, m, a, b),
        came_under(h, cfg, l, a, at, g, pn),
    ensures
        came_under(h, cfg, m, b, at, g, pn),
{
    hide(unprotected);
    let k = PacketKind::OneRtt;
    let (off, seen) = choose|off: nat, seen: nat| #[trigger] came_there(h, cfg, l, a, at, off, seen, g, pn);
    lemma_folds(h, cfg, l, m, a, b);
    let s = lemma_cut(a, b, seen as int);
    lemma_strip_gens(a.take(seen as int), k);
    lemma_strip_gens(b.take(s), k);
    lemma_unprotected(h, cfg, l, m, a, b, ev_data(h[at]), off, g, largest_opened(a.take(seen as int), k));
    assert(came_there(h, cfg, m, b, at, off, s as nat, g, pn));
}

/// A packet opened before act `i`, at its place before the place of act `i`.
proof fn lemma_pair(a: Seq<Act>, b: Seq<Act>, i: int, r: int) -> (x: (int, int))
    requires
        strip(a) == strip(b),
        0 <= r < i < a.len(),
        !is_rec(a[i]) && !is_rec(a[r]),
    ensures
        0 <= x.1 < x.0 < b.len(),
        blank(b[x.0]) == blank(a[i]),
        blank(b[x.1]) == blank(a[r]),
{
    let n = lemma_place(b, a, i);
    assert(a.take(i)[r] == a[r]);
    let q = lemma_place(b.take(n), a.take(i), r);
    assert(b.take(n)[q] == b[q]);
    (n, q)
}

/// An acknowledgment of a packet of generation `n` went, before `at` if it is given.
#[verifier::spinoff_prover]
proof fn lemma_acked(a: Seq<Act>, b: Seq<Act>, n: nat, at: int)
    requires
        strip(a) == strip(b),
    ensures
        acked_before(a, n, at) ==> acked_before(b, n, at),
        update_acked(a, n) ==> update_acked(b, n),
{
    if acked_before(a, n, at) {
        let (i, j, m, r) = choose|i: int, j: int, m: int, r: int| #![trigger a[i]->Sent_ps[j].frames[m], a[r]->Opened_p]
            0 <= i < a.len() && a[i] is Sent && a[i]->Sent_at < at && 0 <= j < a[i]->Sent_ps.len() && a[i]->Sent_ps[j].kind is OneRtt
                && a[i]->Sent_gens[j] == n && 0 <= m < a[i]->Sent_ps[j].frames.len() && 0 <= r < i && a[r] is Opened && a[r]->Opened_p.kind is OneRtt
                && a[r]->Opened_gen == n && (a[i]->Sent_ps[j].frames[m] matches SpecFrame::Ack(x) && ack_contains(x, a[r]->Opened_p.pn));
        let (y, z) = lemma_pair(a, b, i, r);
        assert(b[y] == a[i]);
        assert(b[y]->Sent_ps[j].frames[m] == a[i]->Sent_ps[j].frames[m] && b[z]->Opened_p == a[r]->Opened_p);
    }
    if update_acked(a, n) {
        let (i, j, m, r) = choose|i: int, j: int, m: int, r: int| #![trigger a[i]->Sent_ps[j].frames[m], a[r]->Opened_p]
            0 <= i < a.len() && a[i] is Sent && 0 <= j < a[i]->Sent_ps.len() && a[i]->Sent_ps[j].kind is OneRtt && a[i]->Sent_gens[j] == n
                && 0 <= m < a[i]->Sent_ps[j].frames.len() && 0 <= r < i && a[r] is Opened && a[r]->Opened_p.kind is OneRtt
                && a[r]->Opened_gen == n && (a[i]->Sent_ps[j].frames[m] matches SpecFrame::Ack(x) && ack_contains(x, a[r]->Opened_p.pn));
        let (y, z) = lemma_pair(a, b, i, r);
        assert(b[y] == a[i]);
        assert(b[y]->Sent_ps[j].frames[m] == a[i]->Sent_ps[j].frames[m] && b[z]->Opened_p == a[r]->Opened_p);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_early(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        alike(l, m, a, b),
    ensures
        update_early(h, cfg, l, a) ==> update_early(h, cfg, m, b),
        keys_crossed(h, cfg, l, a) ==> keys_crossed(h, cfg, m, b),
{
    hide(authentic);
    hide(came_under);
    hide(acked_before);
    if update_early(h, cfg, l, a) {
        let (at, g, pn) = choose|at: int, g: nat, pn: u64| #[trigger] came_under(h, cfg, l, a, at, g, pn) && g > 1 && !acked_before(a, (g - 1) as nat, at) && exists|
            x: int,
            off: nat,
            seen: nat,
        | #[trigger] authentic(h, cfg, l, a, x, off, seen, (g - 1) as nat);
        let (x, off, seen) = choose|x: int, off: nat, seen: nat| #[trigger] authentic(h, cfg, l, a, x, off, seen, (g - 1) as nat);
        lemma_came(h, cfg, l, m, a, b, at, g, pn);
        lemma_acked(b, a, (g - 1) as nat, at);
        lemma_authentic(h, cfg, l, m, a, b, x, off, seen, (g - 1) as nat);
    }
    if keys_crossed(h, cfg, l, a) {
        let (at, g, pn, x, f, n) = choose|at: int, g: nat, pn: u64, x: int, f: nat, n: u64| #[trigger] came_under(h, cfg, l, a, at, g, pn) && #[trigger] came_under(h, cfg, l, a, x, f, n)
            && f < g && n > pn;
        lemma_came(h, cfg, l, m, a, b, at, g, pn);
        lemma_came(h, cfg, l, m, a, b, x, f, n);
    }
}

/// `taken_ok` of a 1-RTT packet that comes next.
#[verifier::spinoff_prover]
proof fn lemma_taken_next(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, at: int, off: nat, g: nat, p: SpecPlain)
    requires
        alike(l, m, a, b),
        p.kind is OneRtt,
        taken_ok(h, cfg, l, a, at, off, g, a.len(), p),
    ensures
        taken_ok(h, cfg, m, b, at, off, g, b.len(), p),
{
    hide(keys_of);
    lemma_folds(h, cfg, l, m, a, b);
    lemma_unprotected(h, cfg, l, m, a, b, ev_data(h[at]), off, g, None);
    assert(a.take(a.len() as int) =~= a && b.take(b.len() as int) =~= b);
    lemma_turn(l, m, a, b);
    if p.dcid != l.odcid {
        lemma_issued(h, l, m, p.dcid);
    }
    if discarded(h, cfg, m, b, p.kind) {
        lemma_discarded(h, cfg, m, l, b, a, p.kind);
    }
    if was_opened(b, p.kind, p.pn) {
        lemma_blind_opened(b, a, p.kind, p.pn);
    }
    assert forall|i: int| 0 <= i < b.len() implies ((#[trigger] b[i]) matches Act::Opened { gen: n, p: q, .. } ==> q.kind is OneRtt && n > g
        ==> p.pn < q.pn) by {
        if b[i] is Opened {
            let k = lemma_act_in(b, a, i);
            assert(a[k] is Opened);
        }
    }
}

/// `may_close`'s reasons for the code: a packet of the generation after the client's newest,
pub open spec fn next_early(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, off: nat, p: SpecPlain) -> bool {
    &&& gen_got(a) > 0 && !update_acked(a, gen_got(a))
    &&& taken_ok(h, cfg, l, a, at, off, gen_got(a) + 1, a.len(), p) && p.kind is OneRtt && ev_now(h[at]) <= time_of(h, a)
    &&& unprotected(h, cfg, l, a, ev_data(h[at]), off, p.kind, gen_got(a) + 1, largest_opened(a, p.kind)) matches Ok((Some(q), _)) && q == p
}

/// one under older keys than a packet with a lower number (`under_old_keys`), or an acknowledgment under older keys than what it acknowledges.
pub open spec fn ack_crossed(a: Seq<Act>, i: int, j: int, r: int, m: int) -> bool {
    0 <= i < r < a.len() && a[i] is Sent && 0 <= j < a[i]->Sent_ps.len() && a[i]->Sent_ps[j].kind is OneRtt && a[r] is Opened
        && a[r]->Opened_p.kind is OneRtt && a[r]->Opened_gen < a[i]->Sent_gens[j] && 0 <= m < a[r]->Opened_p.frames.len() && (
    a[r]->Opened_p.frames[m] matches SpecFrame::Ack(x) && ack_contains(x, a[i]->Sent_ps[j].pn))
}

pub open spec fn may_early(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>) -> bool {
    ||| exists|at: int, off: nat, p: SpecPlain| #[trigger] next_early(h, cfg, l, a, at, off, p)
    ||| exists|at: int, off: nat, g: nat, p: SpecPlain| #[trigger] under_old_keys(h, cfg, l, a, at, off, g, p)
    ||| exists|i: int, j: int, r: int, m: int| #[trigger] ack_crossed(a, i, j, r, m)
}

#[verifier::spinoff_prover]
proof fn lemma_may_is(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        may_close(h, cfg, l, a, false, KEY_UPDATE_ERROR),
    ensures
        may_early(h, cfg, l, a),
{
    if gen_got(a) > 0 && !update_acked(a, gen_got(a)) && exists|at: int, off: nat, p: SpecPlain| {
        &&& #[trigger] taken_ok(h, cfg, l, a, at, off, gen_got(a) + 1, a.len(), p) && p.kind is OneRtt && ev_now(h[at]) <= time_of(h, a)
        &&& unprotected(h, cfg, l, a, ev_data(h[at]), off, p.kind, gen_got(a) + 1, largest_opened(a, p.kind)) matches Ok((Some(q), _)) && q == p
    } {
        let (at, off, p) = choose|at: int, off: nat, p: SpecPlain| {
            &&& #[trigger] taken_ok(h, cfg, l, a, at, off, gen_got(a) + 1, a.len(), p) && p.kind is OneRtt && ev_now(h[at]) <= time_of(h, a)
            &&& unprotected(h, cfg, l, a, ev_data(h[at]), off, p.kind, gen_got(a) + 1, largest_opened(a, p.kind)) matches Ok((Some(q), _)) && q == p
        };
        assert(next_early(h, cfg, l, a, at, off, p));
    } else if !(exists|at: int, off: nat, g: nat, p: SpecPlain| #[trigger] under_old_keys(h, cfg, l, a, at, off, g, p)) {
        let (i, j, r, m) = choose|i: int, j: int, r: int, m: int| #![trigger a[i]->Sent_ps[j], a[r]->Opened_p.frames[m]]
            0 <= i < r < a.len() && a[i] is Sent && 0 <= j < a[i]->Sent_ps.len() && a[i]->Sent_ps[j].kind is OneRtt && a[r] is Opened
                && a[r]->Opened_p.kind is OneRtt && a[r]->Opened_gen < a[i]->Sent_gens[j] && 0 <= m < a[r]->Opened_p.frames.len() && (
            a[r]->Opened_p.frames[m] matches SpecFrame::Ack(x) && ack_contains(x, a[i]->Sent_ps[j].pn));
        assert(ack_crossed(a, i, j, r, m));
    }
}

#[verifier::spinoff_prover]
proof fn lemma_is_may(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        may_early(h, cfg, l, a),
    ensures
        may_close(h, cfg, l, a, false, KEY_UPDATE_ERROR),
{
    if exists|at: int, off: nat, p: SpecPlain| #[trigger] next_early(h, cfg, l, a, at, off, p) {
        let (at, off, p) = choose|at: int, off: nat, p: SpecPlain| #[trigger] next_early(h, cfg, l, a, at, off, p);
        assert(taken_ok(h, cfg, l, a, at, off, gen_got(a) + 1, a.len(), p));
    } else if !(exists|at: int, off: nat, g: nat, p: SpecPlain| #[trigger] under_old_keys(h, cfg, l, a, at, off, g, p)) {
        let (i, j, r, m) = choose|i: int, j: int, r: int, m: int| #[trigger] ack_crossed(a, i, j, r, m);
        assert(a[i]->Sent_ps[j].kind is OneRtt && a[r]->Opened_p.frames[m] is Ack);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_next_early(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, at: int, off: nat, p: SpecPlain)
    requires
        alike(l, m, a, b),
        next_early(h, cfg, l, a, at, off, p),
    ensures
        next_early(h, cfg, m, b, at, off, p),
{
    hide(taken_ok);
    let k = PacketKind::OneRtt;
    lemma_folds(h, cfg, l, m, a, b);
    lemma_strip_gens(a, k);
    lemma_strip_gens(b, k);
    let g = gen_got(a);
    lemma_acked(b, a, g, 0);
    lemma_taken_next(h, cfg, l, m, a, b, at, off, g + 1, p);
    lemma_unprotected(h, cfg, l, m, a, b, ev_data(h[at]), off, g + 1, largest_opened(a, k));
}

#[verifier::spinoff_prover]
proof fn lemma_old_keys(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, at: int, off: nat, g: nat, p: SpecPlain)
    requires
        alike(l, m, a, b),
        under_old_keys(h, cfg, l, a, at, off, g, p),
    ensures
        under_old_keys(h, cfg, m, b, at, off, g, p),
{
    hide(unprotected);
    let k = PacketKind::OneRtt;
    lemma_folds(h, cfg, l, m, a, b);
    lemma_strip_gens(a, k);
    lemma_strip_gens(b, k);
    lemma_unprotected(h, cfg, l, m, a, b, ev_data(h[at]), off, g, largest_opened(a, k));
    if p.dcid != l.odcid {
        lemma_issued(h, l, m, p.dcid);
    }
    let i = choose|i: int| 0 <= i < a.len() && ((#[trigger] a[i]) matches Act::Opened { gen, p: q, .. } && q.kind is OneRtt && gen > g && q.pn < p.pn);
    let n = lemma_act_in(a, b, i);
    assert(b[n] is Opened);
}

#[verifier::spinoff_prover]
proof fn lemma_may_early(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        alike(l, m, a, b),
        may_early(h, cfg, l, a),
    ensures
        may_early(h, cfg, m, b),
{
    hide(next_early);
    hide(under_old_keys);
    if exists|at: int, off: nat, p: SpecPlain| #[trigger] next_early(h, cfg, l, a, at, off, p) {
        let (at, off, p) = choose|at: int, off: nat, p: SpecPlain| #[trigger] next_early(h, cfg, l, a, at, off, p);
        lemma_next_early(h, cfg, l, m, a, b, at, off, p);
    } else if exists|at: int, off: nat, g: nat, p: SpecPlain| #[trigger] under_old_keys(h, cfg, l, a, at, off, g, p) {
        let (at, off, g, p) = choose|at: int, off: nat, g: nat, p: SpecPlain| #[trigger] under_old_keys(h, cfg, l, a, at, off, g, p);
        lemma_old_keys(h, cfg, l, m, a, b, at, off, g, p);
    } else {
        let (i, j, r, x) = choose|i: int, j: int, r: int, m: int| #[trigger] ack_crossed(a, i, j, r, m);
        let (y, z) = lemma_pair(a, b, r, i);
        assert(b[z] == a[i]);
        assert(ack_crossed(b, z, j, y, x));
    }
}

// =====================================================================================================================
// CONNECTION_ID_LIMIT_ERROR
// =====================================================================================================================

proof fn lemma_seqs_finite(g: Seq<Fr>)
    ensures
        seqs_issued(g).finite(),
    decreases g.len(),
{
    if g.len() > 0 {
        lemma_seqs_finite(g.drop_last());
    }
}

/// Those told to be retired are no fewer than those of them not yet acknowledged as retired.
#[verifier::spinoff_prover]
proof fn lemma_told(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        may_close(h, cfg, l, a, false, CONNECTION_ID_LIMIT_ERROR),
    ensures
        told_many(cfg, frames_in(h, a)),
{
    let g = frames_in(h, a);
    let x = seqs_issued(g).filter(|q: u64| told_to_retire(g, q) && !retire_acked(h, a, q));
    let y = seqs_issued(g).filter(|q: u64| told_to_retire(g, q));
    lemma_seqs_finite(g);
    assert(x.subset_of(y));
    vstd::set_lib::lemma_len_subset(x, y);
}

// =====================================================================================================================

/// The three codes.
#[verifier::spinoff_prover]
pub proof fn lemma_codes(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>, k: PacketKind, c: u64)
    requires
        same_life(l, m) && life_timed(h, l) && life_timed(h, m),
        alike(l, m, a, b),
        close_known(h, cfg, l, a, k, false, c),
        !broken(h, cfg, l, a, false, c),
        c == AEAD_LIMIT_REACHED || c == KEY_UPDATE_ERROR || c == CONNECTION_ID_LIMIT_ERROR,
    ensures
        close_known(h, cfg, m, b, k, false, c),
{
    lemma_arms(h, cfg, l, a, k, c);
    if c == AEAD_LIMIT_REACHED {
        lemma_aead(h, cfg, l, m, a, b);
    } else if c == KEY_UPDATE_ERROR {
        lemma_key_update(h, cfg, l, m, a, b);
    } else {
        lemma_folds(h, cfg, l, m, a, b);
        if may_close(h, cfg, l, a, false, c) {
            lemma_told(h, cfg, l, a);
        }
    }
    lemma_arms_back(h, cfg, m, b, k, c);
}

/// What `close_known` says of these codes.
pub open spec fn arms(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, c: u64) -> bool {
    ||| may_close(h, cfg, l, a, false, c)
    ||| c == AEAD_LIMIT_REACHED && keys_worn(h, l, a)
    ||| c == KEY_UPDATE_ERROR && (update_early(h, cfg, l, a) || keys_crossed(h, cfg, l, a))
    ||| c == CONNECTION_ID_LIMIT_ERROR && exists|n: int| 0 < n <= frames_in(h, a).len() && frames_in(h, a)[n - 1].f is NewConnectionId && #[trigger] ids_over(
        cfg, frames_in(h, a).take(n))
    ||| c == CONNECTION_ID_LIMIT_ERROR && told_many(cfg, frames_in(h, a))
}

#[verifier::spinoff_prover]
proof fn lemma_arms(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, c: u64)
    requires
        close_known(h, cfg, l, a, k, false, c),
        !broken(h, cfg, l, a, false, c),
        c == AEAD_LIMIT_REACHED || c == KEY_UPDATE_ERROR || c == CONNECTION_ID_LIMIT_ERROR,
    ensures
        arms(h, cfg, l, a, c),
{
}

#[verifier::spinoff_prover]
proof fn lemma_arms_back(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, k: PacketKind, c: u64)
    requires
        arms(h, cfg, l, a, c),
    ensures
        close_known(h, cfg, l, a, k, false, c),
{
}

#[verifier::spinoff_prover]
proof fn lemma_key_update(h: Seq<Ev>, cfg: SpecConfig, l: Life, m: Life, a: Seq<Act>, b: Seq<Act>)
    requires
        alike(l, m, a, b),
        arms(h, cfg, l, a, KEY_UPDATE_ERROR),
    ensures
        arms(h, cfg, m, b, KEY_UPDATE_ERROR),
{
    hide(may_close);
    if may_close(h, cfg, l, a, false, KEY_UPDATE_ERROR) {
        lemma_may_is(h, cfg, l, a);
        lemma_may_early(h, cfg, l, m, a, b);
        lemma_is_may(h, cfg, m, b);
    } else {
        lemma_early(h, cfg, l, m, a, b);
    }
}

} // verus!
