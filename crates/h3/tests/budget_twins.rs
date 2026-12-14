//! The budgeted twins (FD-7) agree with the ghost-cost fns they sit beside. In plain Rust the budget is erased, so a
//! test passes `Tracked::assume_new()` (tests are sanity checks and carry no claim, rule 10).
use h3::frame::*;
use h3::qpack::field_section::*;
use h3::qpack::int::*;
use vstd::prelude::*;

#[test]
fn prefix_int_and_varint() {
    for (n, v) in [(5u8, 10u64), (5, 1337), (8, 0), (7, 1 << 40)] {
        let mut out = Vec::new();
        serialize_prefix_int(n, 0, v, &mut out);
        assert_eq!(parse_prefix_int_w_b(n, &out, Tracked::assume_new()), parse_prefix_int(n, &out));
    }
    for b in [&[0x25u8][..], &[0x7b, 0xbd], &[0xc2, 0x19, 0x7c, 0x5e, 0xff, 0x14, 0xe8, 0x8c], &[0x40]] {
        assert_eq!(wire::varint::parse_varint_w_b(b, Tracked::assume_new()), wire::varint::parse_varint(b));
    }
}

#[test]
fn field_section() {
    let fields = vec![
        FieldLine { name: b":method".to_vec(), value: b"GET".to_vec() },
        FieldLine { name: b"x-a".to_vec(), value: b"hello".to_vec() },
    ];
    let mut out = Vec::new();
    encode_field_section(&fields, &mut out);
    let old = decode_field_section(&out).0.unwrap();
    let new = decode_field_section_b(&out, Tracked::assume_new()).unwrap();
    assert_eq!(old.len(), new.len());
    for (a, b) in old.iter().zip(new.iter()) {
        assert_eq!((&a.name, &a.value), (&b.name, &b.value));
    }
    assert!(decode_field_section_bounded_b(&out, 1 << 16, Tracked::assume_new()).is_ok());
    assert!(decode_field_section_b(&out[..out.len() - 1], Tracked::assume_new()).is_err());
}

#[test]
fn frame_header_and_payload() {
    let mut buf = Vec::new();
    serialize_goaway(7, &mut buf);
    assert_eq!(parse_frame_header_w_b(&buf, Tracked::assume_new()), parse_frame_header_w(&buf).0);
    let hdr = match parse_frame_header_w_b(&buf, Tracked::assume_new()) {
        FrameHeader::Complete { ty, hdr_len, .. } => (ty, hdr_len),
        _ => panic!(),
    };
    let new = parse_frame_payload_b(hdr.0, &buf[hdr.1..], Tracked::assume_new());
    let old = parse_frame_payload(hdr.0, &buf[hdr.1..]).0;
    assert_eq!(format!("{new:?}"), format!("{old:?}"));
    let mut s = Vec::new();
    serialize_settings(&[(1, 0), (6, 4096)], &mut s);
    let h = match parse_frame_header_w_b(&s, Tracked::assume_new()) {
        FrameHeader::Complete { ty, hdr_len, .. } => (ty, hdr_len),
        _ => panic!(),
    };
    let new = parse_frame_payload_b(h.0, &s[h.1..], Tracked::assume_new());
    let old = parse_frame_payload(h.0, &s[h.1..]).0;
    assert_eq!(format!("{new:?}"), format!("{old:?}"));
}
