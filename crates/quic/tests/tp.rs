use vstd::prelude::Tracked;
use quic::codes::TRANSPORT_PARAMETER_ERROR;
use vstd::prelude::Tracked;
use quic::tp::*;

const TPE: u64 = TRANSPORT_PARAMETER_ERROR;

fn hex(s: &str) -> Vec<u8> {
    let s: String = s.split_whitespace().collect();
    (0..s.len()).step_by(2).map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap()).collect()
}

fn client(b: &[u8]) -> Result<TransportParams, u64> {
    parse_transport_params(b, true, Tracked::assume_new()).0
}

#[test]
fn defaults() {
    let d = default_transport_params();
    assert_eq!(d.original_destination_connection_id, None);
    assert_eq!(d.max_idle_timeout, 0);
    assert_eq!(d.stateless_reset_token, None);
    assert_eq!(d.max_udp_payload_size, 65527);
    assert_eq!(d.initial_max_data, 0);
    assert_eq!(d.initial_max_stream_data_bidi_local, 0);
    assert_eq!(d.initial_max_stream_data_bidi_remote, 0);
    assert_eq!(d.initial_max_stream_data_uni, 0);
    assert_eq!(d.initial_max_streams_bidi, 0);
    assert_eq!(d.initial_max_streams_uni, 0);
    assert_eq!(d.ack_delay_exponent, 3);
    assert_eq!(d.max_ack_delay, 25);
    assert!(!d.disable_active_migration);
    assert_eq!(d.active_connection_id_limit, 2);
    assert_eq!(d.initial_source_connection_id, None);
}

/// RFC 9001 §A.2: the client's quic_transport_parameters extension value.
#[test]
fn rfc9001_a2_client_params() {
    let b = hex("0408ffffffffffffffff 05048000ffff 07048000ffff 080110 010480007530 090110
                 0f088394c8f03e515708 06048000ffff");
    assert_eq!(b.len(), 50);
    let want = TransportParams {
        initial_max_data: 0x3fff_ffff_ffff_ffff,
        initial_max_stream_data_bidi_local: 0xffff,
        initial_max_stream_data_bidi_remote: 0xffff,
        initial_max_stream_data_uni: 0xffff,
        initial_max_streams_bidi: 16,
        initial_max_streams_uni: 16,
        max_idle_timeout: 30000,
        initial_source_connection_id: Some(hex("8394c8f03e515708")),
        ..default_transport_params()
    };
    assert_eq!(client(&b), Ok(want));
}

#[test]
fn tp_errors() {
    let cases: Vec<Vec<u8>> = vec![
        hex("0000"),
        [&hex("0210")[..], &[0u8; 16][..]].concat(),
        hex("0e0101"),
        hex("030244af"),
        hex("0a0115"),
        hex("0b0480004000"),
        hex("0c0100"),
        hex("010100010100"),
        hex("010500"),
        hex("01020000"),
        hex("0808d000000000000001"),
        [&hex("0f15")[..], &[0u8; 21][..]].concat(),
    ];
    for b in &cases {
        assert_eq!(client(b), Err(TPE), "{b:02x?}");
    }
    // A truncated ID or Length.
    assert_eq!(client(&hex("40")), Err(TPE));
    assert_eq!(client(&hex("01")), Err(TPE));
    assert_eq!(client(&hex("0140")), Err(TPE));
    // A client's preferred_address and retry_source_connection_id are refused. With `false` this only
    // reads back our own parameters, which never hold the first; stricter than §18.2 for a client.
    assert_eq!(client(&hex("0d00")), Err(TPE));
    assert_eq!(client(&hex("1000")), Err(TPE));
    assert_eq!(parse_transport_params(&hex("0d00"), false, Tracked::assume_new()).0, Err(TPE));
    assert_eq!(parse_transport_params(&[&hex("1015")[..], &[0; 21]].concat(), false, Tracked::assume_new()).0, Err(TPE));
    assert_eq!(parse_transport_params(&hex("1000 1000"), false, Tracked::assume_new()).0, Err(TPE));
    // A duplicate known ID with differing values; uni streams 2^60+1; an empty integer value.
    assert_eq!(client(&hex("0901 00 09088000000000000001")), Err(TPE));
    assert_eq!(client(&hex("0908d000000000000001")), Err(TPE));
    assert_eq!(client(&hex("0e00")), Err(TPE));
    // A duplicate unknown ID (RFC 9000 s7.4), adjacent or apart, equal values or not.
    assert_eq!(client(&hex("1b00 1b00")), Err(TPE));
    assert_eq!(client(&hex("1b01aa 2c00 1b01bb")), Err(TPE));
    assert_eq!(client(&hex("1b00 2c00 1b00")), Err(TPE));
}

#[test]
fn tp_accepts() {
    let d = default_transport_params();
    assert_eq!(client(&hex("030244b0")), Ok(TransportParams { max_udp_payload_size: 1200, ..d }));
    let d = default_transport_params();
    assert_eq!(client(&hex("01024000")), Ok(d));
    assert_eq!(client(&hex("1b02aabb")), Ok(default_transport_params()));
    assert_eq!(client(&hex("40ff00")), Ok(default_transport_params()));
    let d = default_transport_params();
    assert_eq!(client(&hex("0c00")), Ok(TransportParams { disable_active_migration: true, ..d }));
    assert_eq!(client(&[]), Ok(default_transport_params()));
    // Distinct unknown IDs are ignored (a repeat is refused, tp_rejects); the value bounds' edges are accepted.
    assert_eq!(client(&hex("1100 1200")), Ok(default_transport_params()));
    let d = default_transport_params();
    let want = TransportParams {
        initial_max_streams_bidi: 1 << 60,
        ack_delay_exponent: 20,
        max_ack_delay: 0x3fff,
        active_connection_id_limit: 2,
        ..d
    };
    assert_eq!(client(&hex("0808d000000000000000 0a0114 0b027fff 0e0102")), Ok(want));
}

fn server_params() -> TransportParams {
    TransportParams {
        original_destination_connection_id: Some(hex("8394c8f03e515708")),
        initial_source_connection_id: Some(hex("f067a5502a4262b5")),
        stateless_reset_token: Some([0x11; 16]),
        max_idle_timeout: 30000,
        initial_max_data: 1048576,
        initial_max_stream_data_bidi_local: 65536,
        initial_max_stream_data_bidi_remote: 65536,
        initial_max_stream_data_uni: 65536,
        initial_max_streams_bidi: 100,
        initial_max_streams_uni: 3,
        disable_active_migration: true,
        active_connection_id_limit: 4,
        ..default_transport_params()
    }
}

#[test]
fn server_params_roundtrip() {
    let p = server_params();
    let mut out = Vec::new();
    serialize_server_params(&p, &mut out);
    let head = [&hex("00088394c8f03e515708 0f08f067a5502a4262b5 0210")[..], &[0x11; 16][..]].concat();
    assert_eq!(out[..head.len()], head[..]);
    // Then 0x01, 0x03-0x0b, 0x0c and 0x0e, every integer written even at its default.
    let rest = hex("010480007530 03048000fff7 040480100000 050480010000 060480010000
                    070480010000 08024064 090103 0a0103 0b0119 0c00 0e0104");
    assert_eq!(out[head.len()..], rest[..]);
    assert_eq!(parse_transport_params(&out, false, Tracked::assume_new()).0, Ok(server_params()));
    assert_eq!(parse_transport_params(&out, true, Tracked::assume_new()).0, Err(TPE));
    // The proven bound that 4a's EncryptedExtensions budget relies on.
    assert!(out.len() <= MAX_SERVER_TP_LEN);
}

/// After a Retry, 0x10 comes last (§7.3); a client may not send it (§18.2). Three 20-byte IDs fit the bound.
#[test]
fn server_params_after_retry() {
    let p = || TransportParams { retry_source_connection_id: Some(hex("0102030405060708")), ..server_params() };
    let (mut plain, mut out) = (Vec::new(), Vec::new());
    serialize_server_params(&server_params(), &mut plain);
    serialize_server_params(&p(), &mut out);
    assert_eq!(out, [&plain[..], &hex("1008 0102030405060708")[..]].concat());
    assert_eq!(parse_transport_params(&out, false, Tracked::assume_new()).0, Ok(p()));
    assert_eq!(parse_transport_params(&out, true, Tracked::assume_new()).0, Err(TPE));
    let big = 1 << 59;
    let most = TransportParams {
        original_destination_connection_id: Some(vec![1; 20]),
        initial_source_connection_id: Some(vec![2; 20]),
        retry_source_connection_id: Some(vec![3; 20]),
        initial_max_data: big,
        initial_max_streams_bidi: big,
        ..server_params()
    };
    let mut out = Vec::new();
    serialize_server_params(&most, &mut out);
    assert!(out.len() <= MAX_SERVER_TP_LEN);
}

/// The parser fed `b` in pieces of `k` bytes, declared `n` long.
fn stepped(b: &[u8], k: usize) -> Result<TransportParams, u64> {
    use quic::tp_exec::TpParser;
    use vstd::prelude::Tracked;
    let mut p = TpParser::new(b.len(), Tracked::assume_new());
    for q in b.chunks(k) {
        p.feed(q, Tracked::assume_new());
    }
    assert_eq!(p.left(), 0);
    p.finish(Tracked::assume_new())
}

/// `TpParser` gives `parse_transport_params`'s answer however the value is split: accepted, refused, repeated and cut
/// short.
#[test]
fn stepped_parser_agrees() {
    let good = hex("0408ffffffffffffffff 05048000ffff 07048000ffff 080110 010480007530 090110
                    0f088394c8f03e515708 06048000ffff");
    let mut cases = vec![
        vec![],
        good.clone(),
        hex("0000"),
        hex("0e0101"),
        hex("030244af"),
        hex("010500"),
        hex("0a0103 0c00"),
        hex("010100010100"),
        [&hex("0f15")[..], &[0; 21]].concat(),
        // Unknown IDs: distinct, repeated, and one repeated under another encoding.
        hex("1b00 1c0201ff 7fff00"),
        hex("1b00 1c0201ff 1b0107"),
        hex("1b00 401b00"),
    ];
    for i in 0..good.len() {
        cases.push(good[..i].to_vec());
        let mut b = good.clone();
        b[i] ^= 0x41;
        cases.push(b);
    }
    for b in &cases {
        for k in [1, 2, 3, 7, 100] {
            assert_eq!(stepped(b, k), client(b), "{k} {b:02x?}");
        }
    }
}

/// 13000 distinct unknown IDs, in order, reversed and scattered, then with one repeated.
#[test]
fn stepped_parser_many_unknown() {
    let id = |x: u32| [(0x80 | (x >> 24)) as u8, (x >> 16) as u8, (x >> 8) as u8, x as u8, 0];
    let n = 13_000u32;
    let orders: [Box<dyn Fn(u32) -> u32>; 3] =
        [Box::new(|i| i), Box::new(move |i| n - i), Box::new(|i| i.wrapping_mul(0x9e37_79b1) >> 3)];
    for f in &orders {
        let mut b: Vec<u8> = (0..n).flat_map(|i| id(0x100 + f(i))).collect();
        assert!(b.len() <= 0xffff);
        assert!(stepped(&b, 1200).is_ok());
        b.extend(id(0x100 + f(n / 2)));
        assert_eq!(stepped(&b, 1200), Err(TPE));
    }
}

#[test]
fn id_set_slot_bytes() {
    // mem_ids counts CHUNK_SLOT_BYTES for each outer slot
    assert!(
        std::mem::size_of::<byteq::capvec::Slot<byteq::capvec::CapVec<u64>>>() <= quic::tp_ids::CHUNK_SLOT_BYTES
    );
}
