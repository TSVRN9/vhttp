//! The client's packets of the good run: each is opened, and none that its datagram holds is passed over.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::critic::alert::{lemma_opened_act, lemma_opened_fine, act_fine, lemma_one_chunk};
#[cfg(verus_keep_ghost)]
use crate::critic::get::bytes::*;
#[cfg(verus_keep_ghost)]
use crate::critic::get::calm::*;
#[cfg(verus_keep_ghost)]
use crate::critic::get::folds::*;
#[cfg(verus_keep_ghost)]
use crate::critic::get::run::*;
#[cfg(verus_keep_ghost)]
use crate::critic::get::state::*;
#[cfg(verus_keep_ghost)]
use crate::critic::hello::{lemma_hello_act, opens_to};
#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::aead::SpecKeyPair;
#[cfg(verus_keep_ghost)]
use quic::codes::*;
#[cfg(verus_keep_ghost)]
use quic::conn::space_idx;
#[cfg(verus_keep_ghost)]
use quic::datagram::SpecPlain;
#[cfg(verus_keep_ghost)]
use quic::payload::PacketKind;
#[cfg(verus_keep_ghost)]
use tls::flight::Level;

verus! {

/// How the connection's first datagram came: with no token, or in time with the token of the Retry, to the Retry's ID.
#[verifier::opaque]
pub open spec fn led(r: Run) -> bool {
    match r.asked {
        Some(x) => {
            &&& x.pool.len() == crate::io::RAND_POOL && crate::critic::retry_run::first_initial(x.d, x.pool)
            &&& crate::critic::retried::comes_back(r.cfg, x.t, x.pool, r.from, x.d, r.t1, r.d1, r.p)
        },
        None => crate::critic::alert::plain_header(r.d1, r.p),
    }
}

/// The client's datagrams.
#[verifier::opaque]
pub open spec fn bytes_good(r: Run) -> bool {
    &&& r.d1.len() == 1200
    &&& opens_to(r.d1, r.p.dcid, r.p, 1200)
    &&& led(r)
    &&& holds(r.d2, r.hk, false, plain(c_fin(r)))
    &&& holds(r.d3, late_keys(r), r.upd, plain(c_get(r)))
    &&& holds(r.d4, late_keys(r), r.upd, plain(c_close(r)))
}

// ---------------------------------------------------------------------------------------------------------------------
// One packet, any keys
// ---------------------------------------------------------------------------------------------------------------------

/// The key phase never changes the header protection key (RFC 9001 §6: "The header protection key is not updated").
proof fn lemma_same_hp(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, g: nat)
    ensures
        keys_of(h, cfg, l, a, PacketKind::OneRtt, g) is Some ==> keys_of(h, cfg, l, a, PacketKind::OneRtt, 0) is Some && keys_of(
            h,
            cfg,
            l,
            a,
            PacketKind::OneRtt,
            g,
        )->0.rx.hp == keys_of(h, cfg, l, a, PacketKind::OneRtt, 0)->0.rx.hp,
{
}

/// The keys the statement takes the Key Phase bit with.
proof fn lemma_taken_bit(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, g: nat, seen: nat, q: SpecPlain)
    requires
        taken_ok(h, cfg, l, a, at, 0, g, seen, q),
        q.kind is OneRtt,
    ensures
        phase_bit(ev_data(h[at]).skip(0), keys_of(h, cfg, l, a, PacketKind::OneRtt, g)->0.rx.hp) == (g % 2 == 1),
{
    reveal(phase_bit);
}

/// Keys that open a packet are of its Key Phase.
proof fn lemma_wrong_phase(d: Seq<u8>, key: SpecKeyPair, kp: bool, x: Option<SpecKeyPair>, p: SpecPlain)
    requires
        holds(d, key, kp, p),
        p.kind is OneRtt,
        x is Some ==> x->0.rx.hp == key.rx.hp && phase_bit(d.skip(0), x->0.rx.hp) == !kp,
    ensures
        x is None,
{
    assert(d.skip(0) =~= d);
    lemma_bit_is(d, key, kp, p);
}

/// The generation of the packet's keys, `e`, is the newest `n`, or the client begins the first update with it.
pub open spec fn gen_next(a: Seq<Act>, k: PacketKind, e: nat) -> bool {
    let n = if gen_got(a) > gen_sent(a) { gen_got(a) } else { gen_sent(a) };
    if k is OneRtt { n == e || n == 0 && e == 1 } else { e == 0 }
}

/// Of the generations tried, one alone has its Key Phase.
proof fn lemma_one_tried(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, g: nat, e: nat, p: SpecPlain)
    requires
        gen_next(a, PacketKind::OneRtt, e),
        tries_gen(h, cfg, l, a, at, PacketKind::OneRtt, g, p.pn),
        g != e,
    ensures
        (g % 2 == 1) == !(e % 2 == 1),
{
    let n = if gen_got(a) > gen_sent(a) { gen_got(a) } else { gen_sent(a) };
    assert(g == n || g == n + 1 || g + 1 == n);
}

proof fn lemma_other_gen(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, g: nat, d: Seq<u8>, key: SpecKeyPair, e: nat, p: SpecPlain)
    requires
        holds(d, key, e % 2 == 1, p),
        p.kind is OneRtt,
        keys_of(h, cfg, l, a, PacketKind::OneRtt, e) == Some(key),
        phase_bit(d.skip(0), keys_of(h, cfg, l, a, PacketKind::OneRtt, g)->0.rx.hp) == !(e % 2 == 1),
    ensures
        keys_of(h, cfg, l, a, PacketKind::OneRtt, g) is None,
{
    hide(keys_of);
    lemma_same_hp(h, cfg, l, a, g);
    lemma_same_hp(h, cfg, l, a, e);
    lemma_wrong_phase(d, key, e % 2 == 1, keys_of(h, cfg, l, a, PacketKind::OneRtt, g), p);
}

/// A key of its kind but of another generation opens nothing of `d`: there is none, or the packet's Key Phase bit is not its.
proof fn lemma_no_other_gen(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, g: nat, d: Seq<u8>, key: SpecKeyPair, e: nat, p: SpecPlain, q: SpecPlain)
    requires
        holds(d, key, e % 2 == 1, p),
        keys_of(h, cfg, l, a, p.kind, e) == Some(key),
        p.kind is OneRtt ==> phase_bit(d.skip(0), keys_of(h, cfg, l, a, PacketKind::OneRtt, g)->0.rx.hp) == (g % 2 == 1),
        gen_next(a, p.kind, e),
        tries_gen(h, cfg, l, a, at, p.kind, g, q.pn),
    ensures
        g == e || keys_of(h, cfg, l, a, p.kind, g) is None,
{
    if p.kind is OneRtt && g != e {
        lemma_one_tried(h, cfg, l, a, at, g, e, q);
        lemma_other_gen(h, cfg, l, a, g, d, key, e, p);
    }
}

/// Opening the one packet of `d` with any keys gives it, or nothing.
pub proof fn lemma_opens_or_not(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, d: Seq<u8>, k: PacketKind, g: nat, lg: Option<u64>, key: SpecKeyPair,
    kp: bool, p: SpecPlain)
    requires
        holds(d, key, kp, p),
        lg matches Some(n) ==> n < 10,
        k == p.kind ==> keys_of(h, cfg, l, a, k, g) is None || keys_of(h, cfg, l, a, k, g) == Some(key),
    ensures
        unprotected(h, cfg, l, a, d, 0, k, g, lg) == Ok::<(Option<SpecPlain>, nat), (u64, SpecPlain)>(
            (if k == p.kind && keys_of(h, cfg, l, a, k, g) is Some { Some(p) } else { None }, d.len()),
        ),
{
    reveal(holds);
    assert(d.skip(0) =~= d);
    let ks = Seq::new(3, |i: int| if i == space_idx(k) { keys_of(h, cfg, l, a, k, g) } else { None });
    let ls = Seq::new(3, |i: int| lg);
    assert(ks.len() == 3 && low(ls, p.kind));
    assert(ks[space_idx(p.kind)] == if k == p.kind { keys_of(h, cfg, l, a, k, g) } else { None });
}

/// `all_opened` and `errors_seen` of a datagram that holds one packet, opened by its turn's end.
#[verifier::opaque]
pub open spec fn taken_up(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, at: int) -> bool {
    all_opened(h, cfg, l, a, b, at) && errors_seen(h, cfg, l, a, b, at)
}

/// Every packet the statement would have of `d` is the one it holds.
proof fn lemma_one_taken(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, d: Seq<u8>, key: SpecKeyPair, e: nat, p: SpecPlain, off: nat, g: nat, q: SpecPlain)
    requires
        ev_data(h[at]) == d,
        holds(d, key, e % 2 == 1, p),
        keys_of(h, cfg, l, a, p.kind, e) == Some(key),
        gen_next(a, p.kind, e),
        forall|k: PacketKind| (#[trigger] largest_opened(a, k)) matches Some(n) ==> n < 10,
        taken_ok(h, cfg, l, a, at, off, g, a.len(), q),
        tries_gen(h, cfg, l, a, at, q.kind, g, q.pn),
    ensures
        unprotected(h, cfg, l, a, d, off, q.kind, g, read_against(l, a, at, q.kind)) matches Ok((x, _)) && (x is Some ==> x == Some(p)),
{
    lemma_holds_header(d, key, e % 2 == 1, p);
    lemma_one_packet(d, off);
    if q.kind == p.kind {
        if p.kind is OneRtt {
            lemma_taken_bit(h, cfg, l, a, at, g, a.len(), q);
        }
        lemma_no_other_gen(h, cfg, l, a, at, g, d, key, e, p, q);
    }
    lemma_opens_or_not(h, cfg, l, a, d, q.kind, g, read_against(l, a, at, q.kind), key, e % 2 == 1, p);
}

proof fn lemma_taken_up(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, b: Seq<Act>, at: int, d: Seq<u8>, key: SpecKeyPair, e: nat, p: SpecPlain)
    requires
        ev_data(h[at]) == d,
        holds(d, key, e % 2 == 1, p),
        keys_of(h, cfg, l, a, p.kind, e) == Some(key),
        gen_next(a, p.kind, e),
        forall|k: PacketKind| (#[trigger] largest_opened(a, k)) matches Some(n) ==> n < 10,
        was_opened(b, p.kind, p.pn),
    ensures
        taken_up(h, cfg, l, a, b, at),
{
    assert forall|off: nat, g: nat, q: SpecPlain| #[trigger] taken_ok(h, cfg, l, a, at, off, g, a.len(), q) && tries_gen(h, cfg, l, a, at, q.kind, g, q.pn) implies unprotected(
        h,
        cfg,
        l,
        a,
        d,
        off,
        q.kind,
        g,
        read_against(l, a, at, q.kind),
    ) matches Ok((x, _)) && (x is Some ==> x == Some(p)) by {
        lemma_one_taken(h, cfg, l, a, at, d, key, e, p, off, g, q);
    }
    assert(a.take(a.len() as int) =~= a);
    reveal(taken_up);
}

/// The turn's acts have the first.
proof fn lemma_in_turn_first(h: Seq<Ev>, l: Life, at: int)
    requires
        l.acts.len() > 0 && l.acts[0] is Opened,
    ensures
        in_turn(h, l, at).len() > 0 && in_turn(h, l, at)[0] == l.acts[0],
{
    let t = next_clock(h, at);
    if until_tick(l, t) is Some {
        let i = choose|i: int| 0 <= i < l.acts.len() && l.acts[i] == (Act::Tick { at: t });
        assert(i > 0);
    }
}

proof fn lemma_one_opened(a: Seq<Act>)
    requires
        a.len() == 1 && a[0] is Opened,
        a[0]->Opened_p.kind is Initial && a[0]->Opened_p.pn < 10,
    ensures
        gen_got(a) == 0 && gen_sent(a) == 0,
        forall|k: PacketKind| (#[trigger] largest_opened(a, k)) matches Some(n) ==> n < 10,
{
    let e = a.drop_last();
    assert(gen_got(e) == 0 && gen_sent(e) == 0);
    assert forall|k: PacketKind| (#[trigger] largest_opened(a, k)) matches Some(n) ==> n < 10 by {
        assert(largest_opened(e, k) is None);
    }
}

/// The first datagram has nothing but the packet that began the connection.
pub proof fn lemma_first_whole(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int, d: Seq<u8>, p: SpecPlain, n: nat)
    requires
        l.acts.len() > 0 && l.acts[0] == (Act::Opened { at, off: 0, gen: 0, seen: 0, p }),
        l.odcid == p.dcid && p.kind is Initial,
        ev_data(h[at]) == d,
        opens_to(d, p.dcid, p, n),
    ensures
        crate::critic::hello::first_whole(h, cfg, l, at),
{
    let a = l.acts.take(1);
    let b = in_turn(h, l, at);
    reveal(opens_to);
    crate::critic::hello::lemma_first_keys(h, cfg, l, a);
    lemma_one_opened(a);
    lemma_in_turn_first(h, l, at);
    assert(was_opened(b, p.kind, p.pn));
    lemma_taken_up(h, cfg, l, a, b, at, d, quictls::keys::rfc_initial_keys(p.dcid), 0, p);
    reveal(taken_up);
    reveal(crate::critic::hello::first_whole);
}

// ---------------------------------------------------------------------------------------------------------------------
// The run's packets
// ---------------------------------------------------------------------------------------------------------------------

pub proof fn lemma_gens(r: Run, n: nat)
    requires
        n <= 17,
    ensures
        gen_got(upto(r, n)) == if n >= 9 { late_gen(r) } else { 0 },
        gen_sent(upto(r, n)) == if n >= 14 { late_gen(r) } else { 0 },
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_upto(r, m);
        lemma_gens(r, m);
        lemma_each(m as int);
    }
}

pub proof fn lemma_largest(r: Run, n: nat)
    requires
        n <= 17,
        !closes(r) ==> n <= 16,
        r.p.kind is Initial,
    ensures
        largest_opened(upto(r, n), PacketKind::Initial) == if n == 0 { None } else { Some(r.p.pn) },
        largest_opened(upto(r, n), PacketKind::Handshake) == if n <= 4 { None } else { Some(0u64) },
        largest_opened(upto(r, n), PacketKind::OneRtt) == if n <= 8 { None } else if n <= 16 { Some(0u64) } else { Some(1u64) },
    decreases n,
{
    if n > 0 {
        let m = (n - 1) as nat;
        lemma_upto(r, m);
        lemma_largest(r, m);
        lemma_each(m as int);
    }
}

/// Which clock read each event is after.
pub proof fn lemma_turns(r: Run)
    requires
        !r.short,
    ensures
        r.asked is Some ==> forall|i: int| 1 <= i <= 4 ==> #[trigger] tick_of(hist(r), i) == 1,
        tick_of(hist(r), 2 + z(r)) == 1 + z(r) && tick_of(hist(r), 3 + z(r)) == 1 + z(r) && tick_of(hist(r), 4 + z(r)) == 1 + z(r),
        tick_of(hist(r), 5 + z(r)) == 5 + z(r) && tick_of(hist(r), 6 + z(r)) == 5 + z(r) && tick_of(hist(r), 7 + z(r)) == 5 + z(r) && tick_of(hist(r), 8 + z(r)) == 5 + z(r),
        tick_of(hist(r), 9 + z(r)) == 9 + z(r) && tick_of(hist(r), 10 + z(r)) == 9 + z(r) && tick_of(hist(r), 11 + z(r)) == 9 + z(r) && tick_of(hist(r), 12 + z(r)) == 9 + z(r),
        tick_of(hist(r), 13 + z(r)) == 13 + z(r) && tick_of(hist(r), 14 + z(r)) == 13 + z(r) && tick_of(hist(r), 15 + z(r)) == 13 + z(r),
        tick_of(hist(r), 0) == 0 && tick_of(hist(r), 1 + z(r)) == 1 + z(r),
{
    lemma_event(r);
    reveal_with_fuel(tick_of, 5);
}

/// The acts that open a packet after the first.
pub open spec fn opening(i: nat) -> bool {
    i == 4 || i == 8 || i == 16
}

pub open spec fn from_client(r: Run, i: nat) -> SpecPlain {
    act(r, i as int)->Opened_p
}

/// The keys its packet opens with, and its datagram.
pub open spec fn key_for(r: Run, i: nat) -> SpecKeyPair {
    if i == 4 {
        r.hk
    } else {
        late_keys(r)
    }
}

pub open spec fn gen_for(r: Run, i: nat) -> nat {
    if i == 4 {
        0
    } else {
        late_gen(r)
    }
}

pub open spec fn place(r: Run, i: nat) -> int {
    if i == 4 {
        7 + z(r)
    } else if i == 8 {
        11 + z(r)
    } else {
        15 + z(r)
    }
}

/// The keys its packet needs are there.
proof fn lemma_opening_keys(r: Run, i: nat)
    requires
        opening(i),
        i == 16 ==> closes(r),
        good_run(r),
    ensures
        keys_of(hist(r), r.cfg, life(r), upto(r, i), from_client(r, i).kind, gen_for(r, i)) == Some(key_for(r, i)),
{
    hide(keys_of);
    lemma_keys(r, i);
}

/// Its datagram holds it.
proof fn lemma_opening_holds(r: Run, i: nat)
    requires
        opening(i),
        i == 16 ==> closes(r),
        !r.short,
        bytes_good(r),
    ensures
        holds(ev_data(hist(r)[place(r, i)]), key_for(r, i), gen_for(r, i) % 2 == 1, from_client(r, i)),
        hist(r)[place(r, i)] is Recv && 0 <= place(r, i) < hist(r).len(),
{
    reveal(bytes_good);
    assert(hist(r)[place(r, i)] == event(r, place(r, i)));
}

proof fn lemma_opening_turn(r: Run, i: nat)
    requires
        opening(i),
        !r.short,
    ensures
        tick_at(r, i) == Some(tick_of(hist(r), place(r, i))),
{
    lemma_turns(r);
}

pub proof fn lemma_opening(r: Run, i: nat)
    requires
        opening(i),
        i == 16 ==> closes(r),
        good_run(r),
        bytes_good(r),
    ensures
        act(r, i as int) == (Act::Opened { at: place(r, i), off: 0, gen: gen_for(r, i), seen: i, p: from_client(r, i) }),
        holds(ev_data(hist(r)[place(r, i)]), key_for(r, i), gen_for(r, i) % 2 == 1, from_client(r, i)),
        keys_of(hist(r), r.cfg, life(r), upto(r, i), from_client(r, i).kind, gen_for(r, i)) == Some(key_for(r, i)),
        hist(r)[place(r, i)] is Recv && 0 <= place(r, i) < hist(r).len(),
        from_client(r, i).dcid == our_cid(r),
        !(from_client(r, i).kind is Initial),
        tick_at(r, i) == Some(tick_of(hist(r), place(r, i))),
{
    hide(keys_of);
    lemma_opening_holds(r, i);
    lemma_opening_turn(r, i);
    lemma_opening_keys(r, i);
}

/// The ID is ours, its keys are there, it is new.
pub proof fn lemma_take_new(r: Run, i: nat)
    requires
        opening(i),
        i == 16 ==> closes(r),
        good_run(r),
        bytes_good(r),
    ensures
        ours(hist(r), life(r), upto(r, i), our_cid(r)),
        !discarded(hist(r), r.cfg, life(r), upto(r, i), from_client(r, i).kind),
        !was_opened(upto(r, i), from_client(r, i).kind, from_client(r, i).pn),
        i >= 8 ==> hs_complete(hist(r), r.cfg, life(r), upto(r, i)),
{
    let a = upto(r, i);
    lemma_opened(r, i);
    lemma_discarded(r, i);
    lemma_complete(r, i);
    assert(a[2] == act(r, 2));
    assert(a[2]->Sent_ps[0].scid == our_cid(r));
}

/// The ID was drawn for the connection, with its first reset token.
pub proof fn lemma_issued_first(r: Run)
    requires
        good_run(r),
    ensures
        issued_id(hist(r), life(r), our_cid(r)),
{
    let l = life(r);
    lemma_event(r);
    lemma_turns(r);
    assert(cand_off(0) == 0);
    assert(l.ids.contains_key(0) && l.ids[0] == (2 + z(r), crate::io::RAND_POOL as int));
    crate::critic::hello::lemma_drawn_two(hist(r), hist(r).len() as int, Use::Id, r.pool1, l.ids[0].0, 0);
}

/// `taken_ok` of a packet after the first, from its clauses: the only packet of its datagram, taken up at once.
#[verifier::spinoff_prover]
proof fn lemma_taken_is(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, at: int, g: nat, key: SpecKeyPair, p: SpecPlain)
    requires
        0 <= at < h.len() && h[at] is Recv,
        holds(ev_data(h[at]), key, g % 2 == 1, p),
        keys_of(h, cfg, l, a, p.kind, g) == Some(key),
        !(p.kind is Initial),
        issued_id(h, l, p.dcid),
        !discarded(h, cfg, l, a, p.kind) && !was_opened(a, p.kind, p.pn),
        p.kind is OneRtt ==> hs_complete(h, cfg, l, a),
        none_newer(a, g),
    ensures
        taken_ok(h, cfg, l, a, at, 0, g, a.len(), p),
{
    hide(keys_of);
    hide(discarded);
    hide(issued_id);
    let d = ev_data(h[at]);
    lemma_holds_header(d, key, g % 2 == 1, p);
    assert(nth_off(d, 0) == 0);
    assert(packet_at(d, 0));
    assert(a.take(a.len() as int) =~= a);
    assert(d.skip(0) =~= d);
    if p.kind is OneRtt {
        lemma_bit_is(d, key, g % 2 == 1, p);
        reveal(phase_bit);
    }
}

/// No 1-RTT packet before it has newer keys than its own.
pub open spec fn none_newer(a: Seq<Act>, g: nat) -> bool {
    forall|i: int| 0 <= i < a.len() ==> ((#[trigger] a[i]) matches Act::Opened { gen: n, p: q, .. } ==> !(q.kind is OneRtt && n > g))
}

proof fn lemma_none_newer(r: Run, i: nat)
    requires
        opening(i),
    ensures
        none_newer(upto(r, i), gen_for(r, i)),
{
    let a = upto(r, i);
    assert forall|j: int| 0 <= j < a.len() implies ((#[trigger] a[j]) matches Act::Opened { gen: n, p: q, .. } ==> !(q.kind is OneRtt && n > gen_for(
        r,
        i,
    ))) by {
        assert(a[j] == act(r, j));
    }
}

/// It may be taken.
pub proof fn lemma_may_take(r: Run, i: nat)
    requires
        opening(i),
        i == 16 ==> closes(r),
        good_run(r),
        bytes_good(r),
    ensures
        taken_ok(hist(r), r.cfg, life(r), upto(r, i), place(r, i), 0, gen_for(r, i), i, from_client(r, i)),
{
    let a = upto(r, i);
    lemma_opening(r, i);
    lemma_none_newer(r, i);
    lemma_take_new(r, i);
    lemma_issued_first(r);
    assert(a.len() == i);
    lemma_taken_is(hist(r), r.cfg, life(r), a, place(r, i), gen_for(r, i), key_for(r, i), from_client(r, i));
}

pub proof fn lemma_open_act(r: Run, i: nat)
    requires
        opening(i),
        i == 16 ==> closes(r),
        good_run(r),
        bytes_good(r),
    ensures
        act_fine(hist(r), r.cfg, life(r), upto(r, i), act(r, i as int)),
{
    let a = upto(r, i);
    let p = from_client(r, i);
    lemma_opening(r, i);
    lemma_opened(r, i);
    lemma_when(r, i);
    lemma_may_take(r, i);
    lemma_largest(r, i);
    assert(a.take(i as int) =~= a);
    lemma_opens_or_not(hist(r), r.cfg, life(r), a, ev_data(hist(r)[place(r, i)]), p.kind, gen_for(r, i), largest_opened(a, p.kind), key_for(r, i), gen_for(r, i) % 2 == 1, p);
    assert(!(a.last() is Gone)) by {
        assert(a[i - 1] == act(r, i - 1));
    }
    lemma_opened_fine(hist(r), r.cfg, life(r), a, place(r, i), 0, gen_for(r, i), i, p, ev_data(hist(r)[place(r, i)]).len());
    crate::critic::get::settles::lemma_settled(r, i);
    lemma_opened_act(hist(r), r.cfg, life(r), a, place(r, i), 0, gen_for(r, i), i, p);
}

pub proof fn lemma_first_open(r: Run)
    requires
        good_run(r),
        bytes_good(r),
    ensures
        act_fine(hist(r), r.cfg, life(r), upto(r, 0), act(r, 0)),
{
    reveal(bytes_good);
    lemma_event(r);
    lemma_unstopped(r);
    crate::critic::retried::lemma_birth_act(hist(r), r.cfg, life(r), upto(r, 0), 3 + z(r), r.p, r.d1, 1200);
    reveal(act_fine);
}

/// No one asks the server to stop.
proof fn lemma_unstopped(r: Run)
    ensures
        forall|at: int| at <= hist(r).len() ==> !#[trigger] stopped(hist(r), at),
{
    lemma_event(r);
}

/// What the acts before and after say of its keys and its number.
proof fn lemma_open_marks(r: Run, i: nat, b: nat)
    requires
        opening(i),
        i == 16 ==> closes(r),
        i < b <= 17,
    ensures
        gen_next(upto(r, i), from_client(r, i).kind, gen_for(r, i)),
        was_opened(upto(r, b), from_client(r, i).kind, from_client(r, i).pn),
{
    lemma_gens(r, i);
    assert(upto(r, b)[i as int] == act(r, i as int));
}

/// Its datagram is taken up by the end of the turn, after act `b`.
pub proof fn lemma_open_seen(r: Run, i: nat, b: nat)
    requires
        opening(i),
        i == 16 ==> closes(r),
        i < b <= 17,
        good_run(r),
        bytes_good(r),
    ensures
        taken_up(hist(r), r.cfg, life(r), upto(r, i), upto(r, b), place(r, i)),
{
    lemma_opening(r, i);
    lemma_open_marks(r, i, b);
    lemma_first_small(r, i);
    lemma_taken_up(
        hist(r),
        r.cfg,
        life(r),
        upto(r, i),
        upto(r, b),
        place(r, i),
        ev_data(hist(r)[place(r, i)]),
        key_for(r, i),
        gen_for(r, i),
        from_client(r, i),
    );
}

/// Packet numbers so far are small.
pub proof fn lemma_first_small(r: Run, n: nat)
    requires
        n <= 17,
        !closes(r) ==> n <= 16,
        r.p.kind is Initial,
        r.p.pn < 10,
    ensures
        forall|k: PacketKind| (#[trigger] largest_opened(upto(r, n), k)) matches Some(m) ==> m < 10,
{
    lemma_largest(r, n);
}

// ---------------------------------------------------------------------------------------------------------------------
// TLS and HTTP/3 are handed what came
// ---------------------------------------------------------------------------------------------------------------------

proof fn lemma_fed(r: Run, n: nat)
    requires
        n == 1 || n == 5,
        roomy_run(r),
        !r.short,
    ensures
        n == 1 ==> tls_fed(upto(r, n), Level::Initial) == 0 && in_order_of(crypto_chunks(frames_in(hist(r), upto(r, n)), PacketKind::Initial)) == r.ch,
        n == 5 ==> tls_fed(upto(r, n), Level::Handshake) == 0 && in_order_of(crypto_chunks(frames_in(hist(r), upto(r, n)), PacketKind::Handshake))
            == r.fin,
{
    lemma_got(r, n);
    let g = got(r, n);
    reveal_with_fuel(crypto_chunks, 4);
    reveal_with_fuel(tls_fed, 6);
    let e = Seq::<(nat, Seq<u8>)>::empty();
    if n == 1 {
        assert(crypto_chunks(g, PacketKind::Initial) =~= e.push((0nat, r.ch)));
        lemma_one_chunk(r.ch);
        lemma_upto(r, 0);
    } else {
        assert(crypto_chunks(g, PacketKind::Handshake) =~= e.push((0nat, r.fin)));
        lemma_one_chunk(r.fin);
        lemma_upto(r, 0);
        lemma_upto(r, 1);
        lemma_upto(r, 2);
        lemma_upto(r, 3);
        lemma_upto(r, 4);
    }
}

/// What TLS is given is what came, in order.
#[verifier::spinoff_prover]
proof fn lemma_tls_given(r: Run, n: nat)
    requires
        n == 1 || n == 5,
        good_run(r),
    ensures
        act(r, n as int) matches Act::Tls { level, data, rand } && tls_ok(hist(r), upto(r, n), level, data, rand),
{
    lemma_fed(r, n);
    lemma_event(r);
    lemma_turns(r);
    assert(r.ch =~= r.ch.subrange(0, r.ch.len() as int));
    assert(r.fin =~= r.fin.subrange(0, r.fin.len() as int));
}

/// The level it is given for is not over.
#[verifier::spinoff_prover]
proof fn lemma_tls_level(r: Run, n: nat)
    requires
        n == 1 || n == 5,
        good_run(r),
    ensures
        act(r, n as int) matches Act::Tls { level, .. } && !level_over(hist(r), r.cfg, life(r), upto(r, n), level),
{
    lemma_complete(r, n);
    lemma_tls(r, n);
}

/// The act `n` is a call of TLS, `m` the one before it.
#[verifier::spinoff_prover]
proof fn lemma_tls_act_at(r: Run, n: nat, m: int)
    requires
        (n == 1 && m == 0) || (n == 5 && m == 4),
        act(r, n as int) matches Act::Tls { level, data, rand } && tls_ok(hist(r), upto(r, n), level, data, rand) && !level_over(
            hist(r), r.cfg, life(r), upto(r, n), level),
    ensures
        act_fine(hist(r), r.cfg, life(r), upto(r, n), act(r, n as int)),
{
    hide(tls_ok);
    hide(level_over);
    hide(hist);
    hide(life);
    assert(upto(r, n).len() == n && upto(r, n).last() == act(r, m));
    assert(act(r, m) is Opened);
    lemma_let_act(hist(r), r.cfg, life(r), upto(r, n), act(r, n as int));
}

#[verifier::spinoff_prover]
pub proof fn lemma_tls_act(r: Run, n: nat)
    requires
        n == 1 || n == 5,
        good_run(r),
    ensures
        act_fine(hist(r), r.cfg, life(r), upto(r, n), act(r, n as int)),
{
    hide(tls_ok);
    hide(level_over);
    lemma_tls_given(r, n);
    lemma_tls_level(r, n);
    // by case: with `n` open the solver goes through every act of the run
    if n == 1 {
        lemma_tls_act_at(r, 1, 0);
    } else {
        lemma_tls_act_at(r, 5, 4);
    }
}

/// The rest of `act_ok` for what TLS is given and a request answered.
proof fn lemma_let_act(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, x: Act)
    requires
        a.len() > 0 && !(a.last() is Gone),
        x is Tls || x is Reply,
        x matches Act::Tls { level, data, rand } ==> tls_ok(h, a, level, data, rand) && !level_over(h, cfg, l, a, level),
        x matches Act::Reply { id } ==> owed_reply(h, cfg, a, id) is Some && !was_replied(a, id) && holds_owed(h, cfg, l, a, id) && may_reply(h, a, id),
    ensures
        act_fine(h, cfg, l, a, x),
{
    reveal(act_fine);
}

pub proof fn lemma_read_act(r: Run)
    requires
        good_run(r),
    ensures
        act_fine(hist(r), r.cfg, life(r), upto(r, 9), act(r, 9)),
{
    lemma_req_bytes(r, 9);
    lemma_read(r, 9);
    assert(upto(r, 9).last() == act(r, 8));
    reveal(act_fine);
}

proof fn lemma_read_ctrl_ok(r: Run)
    requires
        good_run(r),
    ensures
        read_ok(hist(r), upto(r, 10), act(r, 10)->Read_id, act(r, 10)->Read_n, act(r, 10)->Read_fin),
{
    lemma_ctrl_bytes(r, 10);
    lemma_read(r, 10);
}

pub proof fn lemma_read_ctrl_act(r: Run)
    requires
        good_run(r),
    ensures
        act_fine(hist(r), r.cfg, life(r), upto(r, 10), act(r, 10)),
{
    lemma_read_ctrl_ok(r);
    assert(upto(r, 10).last() == act(r, 9));
    reveal(act_fine);
}

pub proof fn lemma_reply_act(r: Run)
    requires
        good_run(r),
    ensures
        act_fine(hist(r), r.cfg, life(r), upto(r, 11), act(r, 11)),
{
    lemma_read(r, 11);
    assert(upto(r, 11).last() == act(r, 10));
    assert(holds_owed(hist(r), r.cfg, life(r), upto(r, 11), 0)) by {
        reveal(http_good);
    }
    assert forall|i: int| 0 <= i < 11 implies #[trigger] upto(r, 11)[i] != (Act::Reply { id: 0 }) by {
        lemma_each(i);
    }
    lemma_no_error_known(r);
    lemma_request_sound(r);
    lemma_let_act(hist(r), r.cfg, life(r), upto(r, 11), act(r, 11));
}

/// The request read by then has no error.
#[verifier::spinoff_prover]
proof fn lemma_request_sound(r: Run)
    requires
        good_run(r),
    ensures
        unspoilt(hist(r), upto(r, 11), 0),
{
    hide(good_run);
    hide(read_bytes);
    hide(h3::request::rfc_request_stream);
    lemma_request_read(r);
    lemma_request_ok(r);
    reveal(unspoilt);
    reveal(stream_error);
}

/// What HTTP/3 has read of the request (rlimit).
#[verifier::spinoff_prover]
proof fn lemma_request_read(r: Run)
    requires
        good_run(r),
    ensures
        h3_read(upto(r, 11), 0) == (r.req.len(), true),
        read_bytes(hist(r), upto(r, 11), 0) == r.req,
{
    hide(read_bytes);
    lemma_read(r, 11);
    assert(h3_read(upto(r, 11), 0) == read_at(r, 11, 0));
}

/// And the request is good.
#[verifier::spinoff_prover]
proof fn lemma_request_ok(r: Run)
    requires
        good_run(r),
    ensures
        h3::request::rfc_request_stream(r.req, true).1 is None,
{
    hide(h3::request::rfc_request_stream);
    reveal(http_good);
}

/// Nothing of the request was read before the last clock read.
proof fn lemma_no_error_known(r: Run)
    requires
        good_run(r),
    ensures
        !error_known(hist(r), upto(r, 11), 0),
{
    assert forall|n: int| 0 <= n < 11 && #[trigger] upto(r, 11)[n] is Tick implies !stream_error(hist(r), upto(r, 11).take(n), 0) by {
        lemma_each(n);
        lemma_read(r, n as nat);
        lemma_take(r, n as nat, 11);
        assert(read_bytes(hist(r), upto(r, n as nat), 0) =~= Seq::<u8>::empty());
        lemma_nothing_read();
        reveal(stream_error);
    }
    reveal(error_known);
}

/// No bytes are no error.
proof fn lemma_nothing_read()
    ensures
        h3::request::rfc_request_stream(Seq::empty(), false).1 is None,
{
    assert(h3::frame::rfc_frame_header(Seq::<u8>::empty()) is None);
}

pub proof fn lemma_tick_act(r: Run, n: nat)
    requires
        n == 3 || n == 7 || n == 15,
        good_run(r),
    ensures
        act_fine(hist(r), r.cfg, life(r), upto(r, n), act(r, n as int)),
{
    lemma_event(r);
    crate::critic::get::settles::lemma_settled(r, n);
    assert(upto(r, n).last() == act(r, n - 1));
    reveal(act_fine);
}

} // verus!
