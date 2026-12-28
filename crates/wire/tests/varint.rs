use wire::varint::*;

// RFC 9000 Appendix A.1. A trailing 0xAA byte checks that it isn't consumed.
#[test]
fn rfc_a1_samples() {
    let cases: &[(&[u8], u64, usize)] = &[
        (&[0xc2, 0x19, 0x7c, 0x5e, 0xff, 0x14, 0xe8, 0x8c, 0xAA], 151_288_809_941_952_652, 8),
        (&[0x9d, 0x7f, 0x3e, 0x7d, 0xAA], 494_878_333, 4),
        (&[0x7b, 0xbd, 0xAA], 15_293, 2),
        (&[0x25, 0xAA], 37, 1),
        (&[0x40, 0x25, 0xAA], 37, 2), // non-minimal, accepted (§16)
    ];
    for (bytes, v, n) in cases {
        assert_eq!(parse_varint(bytes), Some((*n, *v)));
    }
}

// §16: the encoder writes the shortest form, so a value the peer padded comes back shorter.
#[test]
fn encodes_shortest() {
    let mut out = Vec::new();
    put_varint(37, &mut out);
    assert_eq!(out, [0x25]);
}

#[test]
fn rejects_truncated() {
    for b in [&[][..], &[0x40][..], &[0x80, 0, 0][..], &[0xc0, 0, 0, 0, 0, 0, 0][..]] {
        assert_eq!(parse_varint(b), None);
    }
}

#[test]
fn boundaries_roundtrip() {
    for (v, len) in [
        (0, 1),
        (63, 1),
        (64, 2),
        (16383, 2),
        (16384, 4),
        ((1u64 << 30) - 1, 4),
        (1u64 << 30, 8),
        (VARINT_MAX, 8),
    ] {
        let mut out = vec![0xAA];
        put_varint(v, &mut out);
        assert_eq!(out.len(), 1 + len);
        assert_eq!(parse_varint(&out[1..]), Some((len, v)));
    }
}

#[test]
fn lengths_match_table_4() {
    for (v, len) in [(63, 1), (64, 2), (16384, 4), (1u64 << 30, 8), (VARINT_MAX, 8)] {
        assert_eq!(varint_len(v), len);
    }
}
