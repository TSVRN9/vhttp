//! A good run with a client in it (docs/areas, mastercheck): the server boots and receives the client Initial of RFC 9001
//! Appendix A.2, and the master statement accepts the history. Without such a run a contradiction in what an opened packet
//! must be would go unseen: every connection's account begins with one.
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

proof fn lemma_a_len(ch: Seq<u8>)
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
    let p = a_packet(ch);
    lemma_a_len(ch);
    quic::protect::lemma_rfc_protect_len(p, rfc_initial_keys(a_dcid()).rx);
    vstd::arithmetic::power2::lemma2_to64();
    assert(pow2(31) >= 2);
    theorem_unprotect_protect(p, rfc_initial_keys(a_dcid()), keys, largest, Seq::empty());
    assert(a_datagram(ch) + Seq::<u8>::empty() =~= a_datagram(ch));
    assert(p.frames.skip(1) =~= Seq::<SpecFrame>::empty());
    assert(non_padding(p.frames.skip(1)) =~= Seq::<SpecFrame>::empty());
    assert(non_padding(p.frames) =~= p.frames);
}

/// The server boots, reads its clock, draws its pool and receives `d`.
pub open spec fn hello(h: Seq<Ev>, cfg: SpecConfig, read: u64, from: Addr, d: Seq<u8>) -> bool {
    &&& h.len() == 4
    &&& h[0] == (Ev::Start { cfg })
    &&& h[1] == (Ev::Clock { read, now: read, slept: None })
    &&& h[2] is Rand
    &&& h[3] == (Ev::Recv { now: read, from, bytes: d })
}

/// Its one connection: it opened packet `p` there.
pub open spec fn hello_life(l: Life, p: SpecPlain) -> bool {
    &&& l.odcid == p.dcid
    &&& l.acts.len() == 1
    &&& l.acts[0] == (Act::Opened { at: 3, off: 0, gen: 0, seen: 0, p })
}

/// What `opened_ok` asks of the bytes, for a first Initial.
proof fn lemma_first_opens(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, ch: Seq<u8>)
    requires
        ch.len() == 241,
        l.odcid == a_dcid(),
    ensures
        unprotected(h, cfg, l, a, a_datagram(ch), 0, PacketKind::Initial, 0, None) == Ok::<(Option<SpecPlain>, nat), (u64, SpecPlain)>(
            (Some(a_plain(ch)), 1200),
        ),
{
    let d = a_datagram(ch);
    let keys = Seq::new(
        3,
        |i: int| if i == quic::conn::space_idx(PacketKind::Initial) { keys_of(h, cfg, l, a, PacketKind::Initial, 0) } else { None },
    );
    lemma_a_opens(ch, keys, Seq::new(3, |i: int| None::<u64>));
    assert(d.skip(0) =~= d);
}

proof fn lemma_first_taken(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, p: SpecPlain, read: u64, from: Addr, d: Seq<u8>)
    requires
        hello(h, cfg, read, from, d),
        d.len() > 0,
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

proof fn lemma_first_fresh(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, p: SpecPlain)
    requires
        a.len() == 0,
        p.kind is Initial,
    ensures
        !discarded(h, cfg, l, a, p.kind),
        !was_opened(a, p.kind, p.pn),
        largest_opened(a, p.kind) is None,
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
        taken_ok(h, cfg, l, a, 3, 0, 0, 0, p),
        unprotected(h, cfg, l, a, d, 0, p.kind, 0, largest_opened(a.take(0), p.kind)) == Ok::<(Option<SpecPlain>, nat), (u64, SpecPlain)>(
            (Some(p), n),
        ),
    ensures
        act_ok(h, cfg, l, a, Act::Opened { at: 3, off: 0, gen: 0, seen: 0, p }),
{
    assert(opened_ok(h, cfg, l, a, 3, 0, 0, 0, p));
}

proof fn lemma_hello_life(h: Seq<Ev>, cfg: SpecConfig, l: Life, p: SpecPlain, read: u64, from: Addr, d: Seq<u8>)
    requires
        hello(h, cfg, read, from, d),
        hello_life(l, p),
        act_ok(h, cfg, l, l.acts.take(0), l.acts[0]),
    ensures
        life_ok(h, cfg, l),
{
    assert forall|i: int| 0 <= i < l.acts.len() implies act_ok(h, cfg, l, l.acts.take(i), #[trigger] l.acts[i]) by {
        assert(i == 0);
    }
    assert(born(l) == 3);
}

proof fn lemma_hello_ticks(h: Seq<Ev>, cfg: SpecConfig, read: u64, from: Addr, d: Seq<u8>)
    requires
        hello(h, cfg, read, from, d),
    ensures
        tick_of(h, 3) == 1,
        forall|at: int| 0 <= at < h.len() ==> #[trigger] clock_ok(h, at),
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
proof fn lemma_received_by_birth(h: Seq<Ev>, cfg: SpecConfig, ls: Seq<Life>, at: int)
    requires
        ls.len() == 1,
        born(ls[0]) == at,
        until_tick(ls[0], tick_of(h, at)) is None,
        !names_none(h, ls, at),
    ensures
        received_ok(h, cfg, ls, at),
{
}

proof fn lemma_no_name(h: Seq<Ev>, ls: Seq<Life>, at: int)
    requires
        !(rfc_header(ev_data(h[at]), LOCAL_CID_LEN as nat) matches Some(SpecHeader::UnsupportedVersion { .. })),
    ensures
        !names_none(h, ls, at),
{
}

/// The clauses between connections, when there is one.
proof fn lemma_alone(ls: Seq<Life>)
    requires
        ls.len() == 1,
    ensures
        forall|j: int, k: int, i: int, m: int, at: int| #![trigger takes(ls[j].acts[i], at), takes(ls[k].acts[m], at)]
            0 <= j < ls.len() && 0 <= k < ls.len() && 0 <= i < ls[j].acts.len() && 0 <= m < ls[k].acts.len() && takes(ls[j].acts[i], at)
                && takes(ls[k].acts[m], at) ==> j == k,
        forall|j: int, k: int| 0 <= j < k < ls.len() ==> rand_apart(#[trigger] ls[j], #[trigger] ls[k]),
{
}

/// The clauses over the whole history, from those over its one connection.
proof fn lemma_hello_accounts(h: Seq<Ev>, cfg: SpecConfig, l: Life, read: u64, from: Addr, d: Seq<u8>)
    requires
        hello(h, cfg, read, from, d),
        life_ok(h, cfg, l),
        forall|at: int| 0 <= at < h.len() ==> #[trigger] clock_ok(h, at),
        clocks(h).len() == 1,
        received_ok(h, cfg, seq![l], 3),
    ensures
        accounts(h, cfg, seq![l]),
{
    let ls = seq![l];
    lemma_alone(ls);
    assert forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Recv implies received_ok(h, cfg, ls, at) by {
        assert(at == 3);
    }
    assert forall|at: int| 0 <= at < h.len() && #[trigger] h[at] is Sent implies sent_for(h, ls, at) by {
        assert(at == 0 || at == 1 || at == 2 || at == 3);
    }
}

proof fn lemma_hello_act(h: Seq<Ev>, cfg: SpecConfig, l: Life, a: Seq<Act>, read: u64, from: Addr, ch: Seq<u8>)
    requires
        ch.len() == 241,
        a.len() == 0,
        l.odcid == a_dcid(),
        hello(h, cfg, read, from, a_datagram(ch)),
    ensures
        act_ok(h, cfg, l, a, Act::Opened { at: 3, off: 0, gen: 0, seen: 0, p: a_plain(ch) }),
{
    let d = a_datagram(ch);
    let p = a_plain(ch);
    lemma_a_len(ch);
    quic::protect::lemma_rfc_protect_len(a_packet(ch), rfc_initial_keys(a_dcid()).rx);
    lemma_first_opens(h, cfg, l, a, ch);
    assert(a.take(0) =~= a);
    lemma_first_fresh(h, cfg, l, a, p);
    lemma_first_taken(h, cfg, l, a, p, read, from, d);
    lemma_first_act(h, cfg, l, a, p, read, from, d, 1200);
}

proof fn lemma_a_header(ch: Seq<u8>)
    requires
        ch.len() == 241,
    ensures
        !(rfc_header(a_datagram(ch), LOCAL_CID_LEN as nat) matches Some(SpecHeader::UnsupportedVersion { .. })),
{
    let keys = seq![Some(rfc_initial_keys(a_dcid())), None::<SpecKeyPair>, None::<SpecKeyPair>];
    let lg = seq![None::<u64>, None::<u64>, None::<u64>];
    lemma_a_opens(ch, keys, lg);
    lemma_opened_header(a_datagram(ch), keys, lg, a_plain(ch), 1200);
}

/// The master's account accepts a server that received Appendix A.2's packet, with the connection it begins.
pub proof fn lemma_good_hello(h: Seq<Ev>, cfg: SpecConfig, l: Life, read: u64, from: Addr, ch: Seq<u8>)
    requires
        ch.len() == 241,
        hello(h, cfg, read, from, a_datagram(ch)),
        hello_life(l, a_plain(ch)),
    ensures
        accounts(h, cfg, seq![l]),
{
    let d = a_datagram(ch);
    lemma_hello_act(h, cfg, l, l.acts.take(0), read, from, ch);
    lemma_hello_life(h, cfg, l, a_plain(ch), read, from, d);
    lemma_hello_ticks(h, cfg, read, from, d);
    lemma_hello_untold(l, a_plain(ch));
    lemma_a_header(ch);
    lemma_no_name(h, seq![l], 3);
    lemma_received_by_birth(h, cfg, seq![l], 3);
    lemma_hello_accounts(h, cfg, l, read, from, d);
}

/// The same with the history written out, so that the premises are seen to be met.
pub proof fn lemma_good_first_packet(cfg: SpecConfig, read: u64, pool: Seq<u8>, from: Addr, ch: Seq<u8>)
    requires
        ch.len() == 241,
    ensures
        accounts(
            seq![
                Ev::Start { cfg },
                Ev::Clock { read, now: read, slept: None },
                Ev::Rand { bytes: pool },
                Ev::Recv { now: read, from, bytes: a_datagram(ch) },
            ],
            cfg,
            seq![
                Life {
                    odcid: a_dcid(),
                    tp: Seq::empty(),
                    out: Map::empty(),
                    acts: seq![Act::Opened { at: 3, off: 0, gen: 0, seen: 0, p: a_plain(ch) }],
                },
            ],
        ),
{
    let h = seq![
        Ev::Start { cfg },
        Ev::Clock { read, now: read, slept: None },
        Ev::Rand { bytes: pool },
        Ev::Recv { now: read, from, bytes: a_datagram(ch) },
    ];
    let l = Life {
        odcid: a_dcid(),
        tp: Seq::empty(),
        out: Map::empty(),
        acts: seq![Act::Opened { at: 3, off: 0, gen: 0, seen: 0, p: a_plain(ch) }],
    };
    lemma_good_hello(h, cfg, l, read, from, ch);
}

} // verus!
