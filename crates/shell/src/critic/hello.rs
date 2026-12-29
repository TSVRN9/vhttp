//! A good run with a client in it (docs/areas, mastercheck): the server boots and receives the client Initial of RFC 9001
//! Appendix A.2, and the master statement accepts the history. Without such a run a contradiction in what an opened packet
//! must be would go unseen: every connection's account begins with one.
#[cfg(verus_keep_ghost)]
use vstd::imap::IMap;
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
use crate::master::*;
#[cfg(verus_keep_ghost)]
use crate::theorem::*;
#[cfg(verus_keep_ghost)]
use quic::aead::SpecKeyPair;
#[cfg(verus_keep_ghost)]
use quic::cid::LOCAL_CID_LEN;
#[cfg(verus_keep_ghost)]
use quic::datagram::{out_packet_len, SpecOutPacket, SpecPlain};
#[cfg(verus_keep_ghost)]
use quic::frame::{spec_frame_bytes, SpecFrame};
#[cfg(verus_keep_ghost)]
use quic::header::{rfc_header, SpecHeader};
#[cfg(verus_keep_ghost)]
use quic::payload::{non_padding, spec_frames_bytes, PacketKind};
#[cfg(verus_keep_ghost)]
use quic::protect::{protect_ok, rfc_protect, rfc_unprotect, theorem_unprotect_protect};
#[cfg(verus_keep_ghost)]
use quictls::keys::rfc_initial_keys;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::power2::pow2;

verus! {

/// The client's Destination Connection ID in RFC 9001 Appendix A.
pub open spec fn a_dcid() -> Seq<u8> {
    seq![0x83u8, 0x94, 0xc8, 0xf0, 0x3e, 0x51, 0x57, 0x08]
}

/// Appendix A.2's packet: number 2 in 4 bytes, no Source Connection ID, `ch` in one CRYPTO frame, padded to a payload of 1162
/// bytes. The RFC's `ch` is one ClientHello of 241 bytes; here it is any.
pub open spec fn a_packet(ch: Seq<u8>) -> SpecOutPacket {
    SpecOutPacket {
        kind: PacketKind::Initial,
        dcid: a_dcid(),
        scid: Seq::empty(),
        pn: 2,
        pn_len: 4,
        frames: seq![SpecFrame::Crypto { offset: 0, data: ch }],
        padding: 917,
        spin: false,
    }
}

/// The datagram: that packet under the client's Initial keys (RFC 9001 §5.2).
#[verifier::opaque]
pub open spec fn a_datagram(ch: Seq<u8>) -> Seq<u8> {
    rfc_protect(a_packet(ch), rfc_initial_keys(a_dcid()).rx)
}

/// What the server makes of it.
pub open spec fn a_plain(ch: Seq<u8>) -> SpecPlain {
    SpecPlain {
        kind: PacketKind::Initial,
        dcid: a_dcid(),
        scid: Seq::empty(),
        token: Seq::empty(),
        pn: 2,
        frames: seq![SpecFrame::Crypto { offset: 0, data: ch }],
    }
}

pub proof fn lemma_a_len(ch: Seq<u8>)
    requires
        ch.len() == 241,
    ensures
        out_packet_len(a_packet(ch)) == 1200,
        protect_ok(a_packet(ch)),
{
    let p = a_packet(ch);
    let f = p.frames[0];
    quic::api_spec::conn_vocab::critic::lemma_a_crypto_len(ch);
    assert(spec_frame_bytes(f).len() == 245);
    assert(p.frames.skip(1) =~= Seq::<SpecFrame>::empty());
    assert(spec_frames_bytes(p.frames.skip(1)).len() == 0);
    assert(spec_frames_bytes(p.frames).len() == 245);
}

proof fn lemma_a_is(ch: Seq<u8>)
    ensures
        a_datagram(ch) == rfc_protect(a_packet(ch), rfc_initial_keys(a_dcid()).rx),
{
    reveal(a_datagram);
}

/// Its one frame is no padding.
pub proof fn lemma_a_unpadded(ch: Seq<u8>)
    ensures
        non_padding(a_packet(ch).frames) == a_packet(ch).frames,
{
    let fs = a_packet(ch).frames;
    assert(fs.skip(1) =~= Seq::<SpecFrame>::empty());
    assert(non_padding(fs.skip(1)) =~= Seq::<SpecFrame>::empty());
    assert(non_padding(fs) =~= fs);
}

/// A first Initial packet opens under the keys that protected it, whatever they are.
proof fn lemma_first_unprotects(p: SpecOutPacket, k: SpecKeyPair, keys: Seq<Option<SpecKeyPair>>, largest: Seq<Option<u64>>, ch: Seq<u8>)
    requires
        protect_ok(p),
        p.kind is Initial,
        p.pn == 2 && p.pn_len == 4,
        p.frames == seq![SpecFrame::Crypto { offset: 0, data: ch }],
        out_packet_len(p) == 1200,
        keys.len() == 3 && largest.len() == 3,
        keys[0] == Some(k),
        largest[0] is None,
    ensures
        rfc_protect(p, k.rx).len() == 1200,
        rfc_unprotect(rfc_protect(p, k.rx), keys, largest) == Ok::<(Option<SpecPlain>, nat), (u64, SpecPlain)>(
            (
                Some(
                    SpecPlain {
                        kind: p.kind,
                        dcid: p.dcid,
                        scid: p.scid,
                        token: Seq::empty(),
                        pn: p.pn,
                        frames: non_padding(p.frames),
                    },
                ),
                1200,
            ),
        ),
{
    quic::protect::lemma_rfc_protect_len(p, k.rx);
    assert(pow2(31) >= 2) by {
        vstd::arithmetic::power2::lemma2_to64();
    }
    theorem_unprotect_protect(p, k, keys, largest, Seq::empty());
    assert(rfc_protect(p, k.rx) + Seq::<u8>::empty() =~= rfc_protect(p, k.rx));
}

/// The datagram opens, with the keys its connection ID gives, to that packet and nothing else.
pub proof fn lemma_a_opens(ch: Seq<u8>, keys: Seq<Option<SpecKeyPair>>, largest: Seq<Option<u64>>)
    requires
        ch.len() == 241,
        keys.len() == 3 && largest.len() == 3,
        keys[0] == Some(rfc_initial_keys(a_dcid())),
        largest[0] is None,
    ensures
        a_datagram(ch).len() == 1200,
        rfc_unprotect(a_datagram(ch), keys, largest) == Ok::<(Option<SpecPlain>, nat), (u64, SpecPlain)>((Some(a_plain(ch)), 1200)),
{
    let k = rfc_initial_keys(a_dcid());
    lemma_a_is(ch);
    lemma_a_len(ch);
    lemma_a_unpadded(ch);
    lemma_first_unprotects(a_packet(ch), k, keys, largest, ch);
}

/// What a turn with no timer due draws, its work's pool being `pool`.
pub open spec fn two_pools(pool: Seq<u8>) -> Seq<u8> {
    Seq::new(crate::io::RAND_POOL as nat, |i: int| 0u8) + pool
}

pub proof fn lemma_two_pools(pool: Seq<u8>)
    ensures
        pool.len() == crate::io::RAND_POOL ==> crate::io::second_of(two_pools(pool)) == pool,
        two_pools(pool).len() == crate::io::RAND_POOL + pool.len(),
{
    if pool.len() == crate::io::RAND_POOL {
        assert(crate::io::second_of(two_pools(pool)) =~= pool);
    }
}

/// What a turn drew at `a` of its work's pool, `two_pools` having it.
pub proof fn lemma_drawn_two(h: Seq<Ev>, at: int, u: Use, pool: Seq<u8>, q: int, a: int)
    requires
        pool.len() == crate::io::RAND_POOL,
        0 <= q < at && q < h.len() && tick_of(h, q) > 0,
        h[q] == (Ev::Rand { bytes: two_pools(pool) }),
        pool_spot(u, a) && 0 <= a && a + (8) <= crate::io::RAND_POOL,
    ensures
        drawn_at(h, at, u, pool.subrange(a, a + 8), q, crate::io::RAND_POOL + a),
{
    lemma_two_pools(pool);
    let n: int = 8;
    let o = crate::io::RAND_POOL + a;
    let x = pool.subrange(a, a + n);
    assert(o - crate::io::RAND_POOL == a);
    assert(ev_rand(h[q]).subrange(o, o + x.len()) =~= x);
}

/// The server boots, reads its clock, draws its pool and receives `d`.
pub open spec fn hello(h: Seq<Ev>, cfg: SpecConfig, read: u64, from: Addr, d: Seq<u8>) -> bool {
    &&& h.len() >= 4 && read < u64::MAX
    &&& h[0] == (Ev::Start { cfg })
    &&& h[1] == (Ev::Clock { read, now: read, slept: None }) && read < crate::io::CLOCK_END
    &&& h[2] is Rand
    &&& h[3] == (Ev::Recv { now: read, from, bytes: d })
}

/// Its one connection: it opened packet `p` there.
pub open spec fn hello_life(l: Life, p: SpecPlain) -> bool {
    &&& l.odcid == p.dcid
    &&& l.acts.len() == 1
    &&& l.acts[0] == (Act::Opened { at: 3, off: 0, gen: 0, seen: 0, p })
    &&& l.tp == Seq::<u8>::empty()
    &&& l.out == Map::<u64, Seq<u8>>::empty()
}

/// `d` opens to `p` with the client's Initial keys for `odcid`, whatever other keys there are.
#[verifier::opaque]
pub open spec fn opens_to(d: Seq<u8>, odcid: Seq<u8>, p: SpecPlain, n: nat) -> bool {
    &&& p.pn < 10 && crate::critic::get::bytes::holds(d, rfc_initial_keys(odcid), false, p)
    &&& forall|ks: Seq<Option<SpecKeyPair>>, lg: Seq<Option<u64>>|
        ks.len() == 3 && lg.len() == 3 && ks[0] == Some(rfc_initial_keys(odcid)) && lg[0] is None ==> #[trigger] rfc_unprotect(d, ks, lg)
            == Ok::<(Option<SpecPlain>, nat), (u64, SpecPlain)>((Some(p), n))
}

pub proof fn lemma_a_opens_to(ch: Seq<u8>)
    requires
        ch.len() == 241,
    ensures
        opens_to(a_datagram(ch), a_dcid(), a_plain(ch), 1200),
{
    reveal(opens_to);
    lemma_a_is(ch);
    lemma_a_len(ch);
    lemma_a_unpadded(ch);
    crate::critic::get::bytes::lemma_holds_one(a_packet(ch), rfc_initial_keys(a_dcid()), false, a_plain(ch));
    quic::protect::lemma_protect_g(a_packet(ch), rfc_initial_keys(a_dcid()).rx, false);
    assert forall|ks: Seq<Option<SpecKeyPair>>, lg: Seq<Option<u64>>|
        ks.len() == 3 && lg.len() == 3 && ks[0] == Some(rfc_initial_keys(a_dcid())) && lg[0] is None implies #[trigger] rfc_unprotect(
        a_datagram(ch),
        ks,
        lg,
    ) == Ok::<(Option<SpecPlain>, nat), (u64, SpecPlain)>((Some(a_plain(ch)), 1200)) by {
        lemma_a_opens(ch, ks, lg);
    }
}

/// What `opened_ok` asks of the bytes, for a first Initial.
pub proof fn lemma_first_opens(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, d: Seq<u8>, p: SpecPlain, n: nat)
    requires
        opens_to(d, l.odcid, p, n),
        keys_of(h, cfg, l, a, PacketKind::Initial, 0) == Some(rfc_initial_keys(l.odcid)),
    ensures
        unprotected(h, cfg, l, a, d, 0, PacketKind::Initial, 0, None) == Ok::<(Option<SpecPlain>, nat), (u64, SpecPlain)>((Some(p), n)),
{
    reveal(opens_to);
    assert(d.skip(0) =~= d);
}

pub proof fn lemma_first_keys(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    ensures
        keys_of(h, cfg, l, a, PacketKind::Initial, 0) == Some(rfc_initial_keys(l.odcid)),
{
}

proof fn lemma_first_taken(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, p: SpecPlain, read: u64, from: Addr, d: Seq<u8>)
    requires
        hello(h, cfg, read, from, d),
        d.len() >= 1200,
        a.len() == 0,
        p.kind is Initial,
        p.dcid == l.odcid,
    ensures
        taken_ok(h, cfg, l, a, 3, 0, 0, 0, p),
{
    assert(a.take(0) =~= a);
    assert(nth_off(d, 0) == 0);
    lemma_first_ours(h, l, a);
    lemma_first_fresh(h, cfg, l, a, p);
}

proof fn lemma_first_ours(h: Seq<Ev>, l: Life, a: Seq<Act>)
    requires
        a.len() == 0,
    ensures
        ours(h, l, a, l.odcid),
{
}

pub proof fn lemma_first_fresh(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, p: SpecPlain)
    requires
        a.len() == 0,
        p.kind is Initial,
    ensures
        !discarded(h, cfg, l, a, p.kind),
        !was_opened(a, p.kind, p.pn),
        largest_opened(a, p.kind) is None,
{
}

/// Nothing came before it.
proof fn lemma_first_settled(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>)
    requires
        a.len() == 0,
        h.len() >= 4 && h[3] is Recv,
    ensures
        settled(h, cfg, l, a),
        this_turns(h, a, 3),
{
}

/// No one asked the server to stop.
proof fn lemma_first_unstopped(h: Seq<Ev>, cfg: SpecConfig, read: u64, from: Addr, d: Seq<u8>)
    requires
        hello(h, cfg, read, from, d),
    ensures
        !stopped(h, 3),
{
}

/// The act is allowed.
proof fn lemma_first_act(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, p: SpecPlain, read: u64, from: Addr, d: Seq<u8>, n: nat)
    requires
        hello(h, cfg, read, from, d),
        d.len() >= 1200,
        a.len() == 0,
        p.kind is Initial,
        p.dcid == l.odcid,
        l.odcid.len() >= 8,
        dcid_of(d) == Some(p.dcid),
        taken_ok(h, cfg, l, a, 3, 0, 0, 0, p),
        unprotected(h, cfg, l, a, d, 0, p.kind, 0, largest_opened(a.take(0), p.kind)) == Ok::<(Option<SpecPlain>, nat), (u64, SpecPlain)>(
            (Some(p), n),
        ),
    ensures
        crate::critic::alert::act_fine(h, cfg, l, a, Act::Opened { at: 3, off: 0, gen: 0, seen: 0, p }),
{
    lemma_first_settled(h, cfg, l, a);
    crate::critic::alert::lemma_opened_fine(h, cfg, l, a, 3, 0, 0, 0, p, n);
    lemma_first_unstopped(h, cfg, read, from, d);
    crate::critic::alert::lemma_opened_act(h, cfg, l, a, 3, 0, 0, 0, p);
}

/// It has given no reset token yet.
proof fn lemma_hello_tokens(h: Seq<Ev>, cfg: SpecConfig, l: Life, p: SpecPlain)
    requires
        hello_life(l, p),
        l.ids == IMap::<u64, (int, int)>::empty(),
    ensures
        tokens_ok(h, cfg, l) && ids_drawn_for(h, l),
{
    let a = l.acts;
    assert(frames_out(h, a).len() == 0) by {
        assert(frames_out(h, a.drop_last()).len() == 0);
    }
    let none = Seq::<u64>::empty();
    assert(!quic::tp::tp_dup(none)) by {
        reveal(quic::tp::tp_dup);
    }
    assert(quic::tp::rfc_transport_params(l.tp, false) == Ok::<quic::tp::SpecTp, u64>(quic::tp::spec_default_tp()));
}

pub proof fn lemma_one_act(h: Seq<Ev>, cfg: SpecConfig, l: Life)
    requires
        l.acts.len() == 1,
        tokens_ok(h, cfg, l) && ids_drawn_for(h, l),
        crate::critic::alert::act_fine(h, cfg, l, l.acts.take(0), l.acts[0]),
    ensures
        crate::critic::alert::acts_fine(h, cfg, l),
        crate::critic::alert::tokens_fine(h, cfg, l),
{
    reveal(crate::critic::alert::acts_fine);
    reveal(crate::critic::alert::tokens_fine);
}

proof fn lemma_hello_life(h: Seq<Ev>, cfg: SpecConfig, l: Life, p: SpecPlain, read: u64, from: Addr, d: Seq<u8>)
    requires
        hello(h, cfg, read, from, d),
        h.len() == 4,
        hello_life(l, p),
        tokens_ok(h, cfg, l) && ids_drawn_for(h, l),
        crate::critic::alert::act_fine(h, cfg, l, l.acts.take(0), l.acts[0]),
    ensures
        life_ok(h, cfg, l),
{
    lemma_one_act(h, cfg, l);
    assert(born(l) == 3);
    crate::critic::get::whole::lemma_life_is(h, cfg, l);
    reveal(crate::critic::alert::life_fine);
}

proof fn lemma_hello_ticks(h: Seq<Ev>, cfg: SpecConfig, read: u64, from: Addr, d: Seq<u8>)
    requires
        hello(h, cfg, read, from, d),
        h.len() == 4,
    ensures
        tick_of(h, 3) == 1,
        one_clock(h),
        clocks(h).len() == 1,
{
    reveal_with_fuel(tick_of, 4);
    reveal_with_fuel(clocks, 5);
    assert(tick_of(h, 0) == 0 && tick_of(h, 3) == 1);
    assert forall|at: int| 0 <= at < h.len() implies #[trigger] clock_ok(h, at) by {
        assert(at == 0 || at == 1 || at == 2 || at == 3);
    }
}

/// A datagram whose first packet opens has no header of an unknown version.
proof fn lemma_opened_header(d: Seq<u8>, keys: Seq<Option<SpecKeyPair>>, lg: Seq<Option<u64>>, p: SpecPlain, n: nat)
    requires
        rfc_unprotect(d, keys, lg) == Ok::<(Option<SpecPlain>, nat), (u64, SpecPlain)>((Some(p), n)),
    ensures
        !(rfc_header(d, LOCAL_CID_LEN as nat) matches Some(SpecHeader::UnsupportedVersion { .. })),
        p.kind is Initial ==> quic::stateless::rfc_reset_dcid(d) is None,
{
}

proof fn lemma_hello_untold(l: Life, p: SpecPlain)
    requires
        hello_life(l, p),
    ensures
        born(l) == 3,
        forall|at: int| #[trigger] until_tick(l, at) is None,
{
}

/// A datagram that began the one connection there is was taken up.
pub proof fn lemma_received_by_birth(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int)
    requires
        begins_at(ls, at),
        forall|j: int| 0 <= j < ls.len() ==> first_whole(h, cfg, #[trigger] ls[j], at),
        forall|j: int| 0 <= j < ls.len() ==> until_tick(#[trigger] ls[j], tick_of(h, at)) is None,
        crate::critic::answers::version_ours(ev_data(h[at])),
        // a long header: no reset is owed (RFC 9000 §10.3)
        quic::stateless::rfc_reset_dcid(ev_data(h[at])) is None,
    ensures
        received_ok(h, cfg, ls, at) && answered_ok(h, cfg, ls, at),
{
    crate::critic::answers::lemma_no_answer(h, cfg, ls, at);
    crate::critic::answers::lemma_version_ours(h, cfg, ls, at);
    reveal(first_whole);
}

pub proof fn lemma_no_name(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int)
    requires
        !(rfc_header(ev_data(h[at]), LOCAL_CID_LEN as nat) matches Some(SpecHeader::UnsupportedVersion { .. })),
    ensures
        !names_none(h, cfg, ls, at),
        crate::critic::answers::version_ours(ev_data(h[at])),
{
    reveal(crate::critic::answers::version_ours);
}

/// The clauses between connections, when there is one.
pub proof fn lemma_alone(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>)
    requires
        ls.len() == 1,
    ensures
        forall|j: int, k: int, i: int, m: int, at: int| #![trigger takes(ls[j].acts[i], at), takes(ls[k].acts[m], at)]
            0 <= j < ls.len() && 0 <= k < ls.len() && 0 <= i < ls[j].acts.len() && 0 <= m < ls[k].acts.len() && takes(ls[j].acts[i], at)
                && takes(ls[k].acts[m], at) ==> j == k,
        forall|j: int, k: int| 0 <= j < k < ls.len() ==> rand_apart(#[trigger] ls[j], #[trigger] ls[k]) && ids_apart(h, cfg, ls[j], ls[k]),
{
}

/// The clauses over the whole history, from those over its one connection.
proof fn lemma_hello_events(h: Seq<Ev>, cfg: SpecConfig, read: u64, from: Addr, d: Seq<u8>)
    requires
        hello(h, cfg, read, from, d),
        h.len() == 4,
    ensures
        forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Recv ==> at == 3,
        forall|at: int| 0 <= at < h.len() ==> !(#[trigger] h[at] is Sent),
        h.len() > 0 && h[0] == (Ev::Start { cfg }),
{
    assert forall|at: int| 0 <= at < h.len() implies !(#[trigger] h[at] is Sent) && (h[at] is Recv ==> at == 3) by {
        assert(at == 0 || at == 1 || at == 2 || at == 3);
    }
}

#[verifier::spinoff_prover]
proof fn lemma_hello_proved(h: Seq<Ev>, cfg: SpecConfig, l: Life, ls: Seq<Life>)
    requires
        ls.len() == 1 && ls[0] == l,
        life_ok(h, cfg, l),
        close_last(l),
        closes_first(h, cfg, l),
        gone_known(h, cfg, l),
        gone_waited(h, cfg, l),
        gone_kept(h, cfg, l),
        gone_took(h, cfg, l),
        crate::critic::first::none_piled(h, cfg, l),
        one_clock(h),
        received_ok(h, cfg, ls, 3) && answered_ok(h, cfg, ls, 3),
        h.len() > 0 && h[0] == (Ev::Start { cfg }),
        forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Recv ==> at == 3,
        forall|at: int| 0 <= at < h.len() ==> !(#[trigger] h[at] is Sent),
        woken_by(h, cfg, l),
        dgrams_spun(l),
        resets_unreplied(l),
    ensures
        accounts_proved(h, cfg, ls),
        recovery_proved(h, cfg, ls),
{
    crate::critic::begun::lemma_received_begun(h, cfg, ls, 3);
    crate::critic::get::whole::lemma_proved_is(h, cfg, l, ls);
}

#[verifier::spinoff_prover]
proof fn lemma_hello_turns(h: Seq<Ev>, cfg: SpecConfig, l: Life, ls: Seq<Life>)
    requires
        ls.len() == 1 && ls[0] == l,
        forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Recv ==> at == 3,
        l.acts.len() > 0 && born(l) == 3,
    ensures
        born_turns(h, cfg, ls),
{
    assert(born(ls[0]) == 3);
    crate::critic::begun::lemma_turn_last(h, cfg, ls);
}

#[verifier::spinoff_prover]
proof fn lemma_hello_accounts(h: Seq<Ev>, cfg: SpecConfig, l: Life, ls: Seq<Life>)
    requires
        ls.len() == 1 && ls[0] == l,
        life_ok(h, cfg, l),
        forall|i: int| 0 <= i < l.acts.len() ==> !(#[trigger] l.acts[i] is Pto),
        close_last(l),
        closes_first(h, cfg, l),
        gone_known(h, cfg, l),
        gone_waited(h, cfg, l),
        gone_kept(h, cfg, l),
        gone_took(h, cfg, l),
        crate::critic::first::none_piled(h, cfg, l),
        one_clock(h),
        clocks(h).len() == 1,
        received_ok(h, cfg, ls, 3) && answered_ok(h, cfg, ls, 3),
        h.len() > 0 && h[0] == (Ev::Start { cfg }),
        forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Recv ==> at == 3,
        forall|at: int| 0 <= at < h.len() ==> !(#[trigger] h[at] is Sent),
        woken_by(h, cfg, l),
        l.acts.len() > 0 && born(l) == 3,
        dgrams_spun(l),
        resets_unreplied(l),
    ensures
        accounts(h, cfg, ls),
{
    lemma_hello_proved(h, cfg, l, ls);
    lemma_hello_turns(h, cfg, l, ls);
}

pub proof fn lemma_hello_act(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, p: SpecPlain, read: u64, from: Addr, d: Seq<u8>, n: nat)
    requires
        hello(h, cfg, read, from, d),
        d.len() >= 1200,
        a.len() == 0,
        p.kind is Initial,
        p.dcid == l.odcid,
        l.odcid.len() >= 8,
        opens_to(d, l.odcid, p, n),
    ensures
        crate::critic::alert::act_fine(h, cfg, l, a, Act::Opened { at: 3, off: 0, gen: 0, seen: 0, p }),
{
    lemma_first_keys(h, cfg, l, a);
    lemma_first_opens(h, cfg, l, a, d, p, n);
    assert(a.take(0) =~= a);
    lemma_first_fresh(h, cfg, l, a, p);
    lemma_first_taken(h, cfg, l, a, p, read, from, d);
    lemma_opens_names(d, l.odcid, p, n);
    lemma_first_act(h, cfg, l, a, p, read, from, d, n);
}

/// Its header has that connection ID.
pub proof fn lemma_opens_names(d: Seq<u8>, odcid: Seq<u8>, p: SpecPlain, n: nat)
    requires
        opens_to(d, odcid, p, n),
    ensures
        dcid_of(d) == Some(p.dcid),
{
    reveal(opens_to);
    crate::critic::get::bytes::lemma_holds_header(d, rfc_initial_keys(odcid), false, p);
}

/// The datagram `h[at]` that began `l` had nothing else for it.
#[verifier::opaque]
pub open spec fn first_whole(h: Seq<Ev>, cfg: SpecConfig, l: Life, at: int) -> bool {
    all_opened(h, cfg, l, l.acts.take(1), in_turn(h, l, at), at) && errors_seen(h, cfg, l, l.acts.take(1), in_turn(h, l, at), at)
}

pub proof fn lemma_a_size(ch: Seq<u8>)
    requires
        ch.len() == 241,
    ensures
        a_datagram(ch).len() == 1200,
{
    reveal(a_datagram);
    lemma_a_len(ch);
    quic::protect::lemma_rfc_protect_len(a_packet(ch), rfc_initial_keys(a_dcid()).rx);
}

/// Keys of three levels, the first being `k`.
proof fn lemma_only_keys(k: SpecKeyPair) -> (r: (Seq<Option<SpecKeyPair>>, Seq<Option<u64>>))
    ensures
        r.0.len() == 3 && r.1.len() == 3,
        r.0[0] == Some(k) && r.1[0] is None,
{
    (Seq::new(3, |i: int| Some(k)), Seq::new(3, |i: int| None::<u64>))
}

/// A datagram that opens as an Initial has a long header of our version.
proof fn lemma_opens_header(d: Seq<u8>, odcid: Seq<u8>, p: SpecPlain, n: nat)
    requires
        opens_to(d, odcid, p, n),
        p.kind is Initial,
    ensures
        !(rfc_header(d, LOCAL_CID_LEN as nat) matches Some(SpecHeader::UnsupportedVersion { .. })),
        quic::stateless::rfc_reset_dcid(d) is None,
{
    hide(rfc_unprotect);
    hide(rfc_header);
    hide(rfc_initial_keys);
    hide(quic::stateless::rfc_reset_dcid);
    let (keys, lg) = lemma_only_keys(rfc_initial_keys(odcid));
    reveal(opens_to);
    lemma_opened_header(d, keys, lg, p, n);
}

pub proof fn lemma_a_header(ch: Seq<u8>)
    requires
        ch.len() == 241,
    ensures
        !(rfc_header(a_datagram(ch), LOCAL_CID_LEN as nat) matches Some(SpecHeader::UnsupportedVersion { .. })),
        quic::stateless::rfc_reset_dcid(a_datagram(ch)) is None,
{
    lemma_a_opens_to(ch);
    lemma_opens_header(a_datagram(ch), a_dcid(), a_plain(ch), 1200);
}

proof fn lemma_hello_receives(h: Seq<Ev>, cfg: SpecConfig, l: Life, ls: Seq<Life>, p: SpecPlain, read: u64, from: Addr, d: Seq<u8>)
    requires
        hello(h, cfg, read, from, d),
        h.len() == 4,
        hello_life(l, p),
        ls.len() == 1 && ls[0] == l,
        crate::critic::answers::version_ours(ev_data(h[3])),
        quic::stateless::rfc_reset_dcid(ev_data(h[3])) is None,
        first_whole(h, cfg, l, 3),
    ensures
        received_ok(h, cfg, ls, 3) && answered_ok(h, cfg, ls, 3),
{
    lemma_hello_untold(l, p);
    lemma_received_by_birth(h, cfg, ls, 3);
}

/// The master's account accepts a server that received a first Initial that opens, with the connection it begins.
proof fn lemma_good_first(h: Seq<Ev>, cfg: SpecConfig, l: Life, ls: Seq<Life>, p: SpecPlain, read: u64, from: Addr, d: Seq<u8>)
    requires
        hello(h, cfg, read, from, d),
        h.len() == 4,
        hello_life(l, p),
        ls.len() == 1 && ls[0] == l,
        tokens_ok(h, cfg, l) && ids_drawn_for(h, l),
        crate::critic::alert::act_fine(h, cfg, l, l.acts.take(0), l.acts[0]),
        crate::critic::answers::version_ours(ev_data(h[3])),
        quic::stateless::rfc_reset_dcid(ev_data(h[3])) is None,
        first_whole(h, cfg, l, 3),
    ensures
        accounts(h, cfg, ls),
{
    lemma_hello_life(h, cfg, l, p, read, from, d);
    lemma_hello_ticks(h, cfg, read, from, d);
    lemma_hello_receives(h, cfg, l, ls, p, read, from, d);
    lemma_hello_events(h, cfg, read, from, d);
    crate::critic::shut::lemma_one_datagram(l, 0);
    crate::critic::first::lemma_open_first(h, cfg, l, 0);
    assert forall|i: int| 0 <= i < l.acts.len() implies !(#[trigger] l.acts[i] is Pto) by {
        assert(i == 0);
    }
    crate::critic::slept::lemma_no_wait(h, cfg, l);
    assert(gone_known(h, cfg, l) && gone_waited(h, cfg, l) && gone_kept(h, cfg, l) && gone_took(h, cfg, l));
    crate::critic::asked::lemma_flat_spun(l);
    crate::critic::asked::lemma_never_reset(l);
    lemma_hello_accounts(h, cfg, l, ls);
}

/// The same from the bytes alone.
proof fn lemma_good_opening(h: Seq<Ev>, cfg: SpecConfig, l: Life, ls: Seq<Life>, p: SpecPlain, read: u64, from: Addr, d: Seq<u8>, n: nat)
    requires
        hello(h, cfg, read, from, d),
        h.len() == 4,
        hello_life(l, p),
        ls.len() == 1 && ls[0] == l,
        l.ids == IMap::<u64, (int, int)>::empty(),
        d.len() >= 1200,
        p.kind is Initial,
        p.dcid.len() >= 8,
        opens_to(d, p.dcid, p, n),
        !(rfc_header(d, LOCAL_CID_LEN as nat) matches Some(SpecHeader::UnsupportedVersion { .. })),
        quic::stateless::rfc_reset_dcid(d) is None,
    ensures
        accounts(h, cfg, ls),
{
    lemma_hello_act(h, cfg, l, l.acts.take(0), p, read, from, d, n);
    lemma_no_name(h, cfg, ls, 3);
    lemma_hello_tokens(h, cfg, l, p);
    crate::critic::get::opens::lemma_first_whole(h, cfg, l, 3, d, p, n);
    lemma_good_first(h, cfg, l, ls, p, read, from, d);
}

/// The history and its one connection, written out.
pub open spec fn a_run(cfg: SpecConfig, read: u64, pool: Seq<u8>, from: Addr, d: Seq<u8>) -> Seq<Ev> {
    Seq::empty().push(Ev::Start { cfg }).push(Ev::Clock { read, now: read, slept: None }).push(Ev::Rand { bytes: two_pools(pool) }).push(
        Ev::Recv { now: read, from, bytes: d },
    )
}

pub open spec fn a_life(p: SpecPlain) -> Life {
    Life {
        odcid: p.dcid,
        tp: Seq::empty(),
        out: Map::empty(),
        ids: IMap::empty(),
        chals: IMap::empty(),
        acts: Seq::empty().push(Act::Opened { at: 3, off: 0, gen: 0, seen: 0, p }),
    }
}

proof fn lemma_a_run(cfg: SpecConfig, read: u64, pool: Seq<u8>, from: Addr, d: Seq<u8>, p: SpecPlain)
    requires
        read < crate::io::CLOCK_END,
    ensures
        a_run(cfg, read, pool, from, d).len() == 4,
        hello(a_run(cfg, read, pool, from, d), cfg, read, from, d),
        hello_life(a_life(p), p),
        a_life(p).ids == IMap::<u64, (int, int)>::empty(),
{
}

pub proof fn lemma_a_facts(ch: Seq<u8>)
    ensures
        a_plain(ch).kind is Initial,
        a_plain(ch).dcid == a_dcid(),
        a_dcid().len() == 8,
{
}

/// The master's account accepts a server that boots and receives the client Initial of RFC 9001 Appendix A.2, with the
/// connection it begins.
pub proof fn lemma_good_first_packet(cfg: SpecConfig, read: u64, pool: Seq<u8>, from: Addr, ch: Seq<u8>)
    requires
        read < crate::io::CLOCK_END,
        ch.len() == 241,
    ensures
        accounts(a_run(cfg, read, pool, from, a_datagram(ch)), cfg, Seq::empty().push(a_life(a_plain(ch)))),
{
    lemma_a_facts(ch);
    lemma_a_size(ch);
    lemma_a_opens_to(ch);
    lemma_a_header(ch);
    lemma_good_run(cfg, read, pool, from, a_datagram(ch), a_plain(ch), 1200);
}

proof fn lemma_good_run(cfg: SpecConfig, read: u64, pool: Seq<u8>, from: Addr, d: Seq<u8>, p: SpecPlain, n: nat)
    requires
        read < crate::io::CLOCK_END,
        d.len() >= 1200,
        p.kind is Initial,
        p.dcid.len() >= 8,
        opens_to(d, p.dcid, p, n),
        !(rfc_header(d, LOCAL_CID_LEN as nat) matches Some(SpecHeader::UnsupportedVersion { .. })),
        quic::stateless::rfc_reset_dcid(d) is None,
    ensures
        accounts(a_run(cfg, read, pool, from, d), cfg, Seq::empty().push(a_life(p))),
{
    lemma_a_run(cfg, read, pool, from, d, p);
    lemma_good_opening(a_run(cfg, read, pool, from, d), cfg, a_life(p), Seq::empty().push(a_life(p)), p, read, from, d, n);
}

} // verus!
