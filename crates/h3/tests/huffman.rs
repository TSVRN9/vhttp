use h3::qpack::huffman_table::huff_code;

/// Reference encoder: codes packed MSB-first, final byte padded with ones (RFC 7541 §5.2).
fn encode(s: &[u8]) -> Vec<u8> {
    let (mut acc, mut n, mut out) = (0u64, 0u32, Vec::new());
    for &b in s {
        let (code, len) = huff_code(b as u16);
        acc = (acc << len) | code as u64;
        n += len as u32;
        while n >= 8 {
            n -= 8;
            out.push((acc >> n) as u8);
        }
    }
    if n > 0 {
        out.push(((acc << (8 - n)) | ((1 << (8 - n)) - 1)) as u8);
    }
    out
}

fn dec(hex: &str) -> Option<Vec<u8>> {
    let h: String = hex.split_whitespace().collect();
    let bytes: Vec<u8> = (0..h.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&h[i..i + 2], 16).unwrap())
        .collect();
    huffman_decode(&bytes).0
}

#[test]
fn rfc7541_c4_strings() {
    assert_eq!(
        dec("f1e3 c2e5 f23a 6ba0 ab90 f4ff").as_deref(),
        Some(&b"www.example.com"[..])
    );
    assert_eq!(dec("a8eb 1064 9cbf").as_deref(), Some(&b"no-cache"[..]));
    assert_eq!(
        dec("25a8 49e9 5ba9 7d7f").as_deref(),
        Some(&b"custom-key"[..])
    );
    assert_eq!(
        dec("25a8 49e9 5bb8 e8b4 bf").as_deref(),
        Some(&b"custom-value"[..])
    );
}

#[test]
fn huffman_padding() {
    assert_eq!(huffman_decode(&[]).0, Some(vec![]));
    assert_eq!(huffman_decode(&[0xff]).0, None);
    // www.example.com is 89 bits, so its last byte holds 7 padding bits; clear the final one.
    let mut www = encode(b"www.example.com");
    assert_eq!(
        www,
        [0xf1, 0xe3, 0xc2, 0xe5, 0xf2, 0x3a, 0x6b, 0xa0, 0xab, 0x90, 0xf4, 0xff]
    );
    *www.last_mut().unwrap() = 0xfe;
    assert_eq!(huffman_decode(&www).0, None);
    assert_eq!(huffman_decode(&[0xff, 0xff, 0xff, 0xff]).0, None);
    for b in 0..=255u8 {
        assert_eq!(huffman_decode(&encode(&[b])).0, Some(vec![b]), "byte {b}");
    }
    let all: Vec<u8> = (0..=255).collect();
    assert_eq!(huffman_decode(&encode(&all)).0, Some(all));
}

#[test]
fn huffman_eos_after_symbol() {
    // 'a' then EOS (30 ones), padded with ones: an embedded EOS is an error.
    let (code, len) = huff_code(b'a' as u16);
    let bits = ((code as u64) << 30) | ((1u64 << 30) - 1);
    let n = len as u32 + 30;
    let pad = (8 - n % 8) % 8;
    let bits = (bits << pad) | ((1u64 << pad) - 1);
    let bytes: Vec<u8> = (0..(n + pad) / 8).rev().map(|i| (bits >> (8 * i)) as u8).collect();
    assert_eq!(huffman_decode(&bytes).0, None);
}

#[test]
fn huffman_eos_padding() {
    // 'a' is 5 bits (00011): n of them are 5·n bits, padded with ones to whole bytes, so the bit length is not a
    // multiple of 5 but for n = 8; each decodes to exactly the n symbols, at most 8·len/5.
    for n in 1..=9 {
        let s = vec![b'a'; n];
        let e = encode(&s);
        assert_eq!(e.len(), (5 * n).div_ceil(8));
        assert!(5 * n <= 8 * e.len());
        assert_eq!(huffman_decode(&e).0, Some(s), "{n} 'a'");
    }
}

/// The resumable machine, byte by byte, agrees with `huffman_decode` (sanity only).
#[test]
fn resumable_machine_matches_whole() {
    use h3::qpack::huffman::{huf_feed_b, huf_is_done, huf_new};
    use vstd::prelude::*;
    for s in [&b"www.example.com"[..], b"no-cache", b"custom-key", b"", b"\x00\xff\x80 ~"] {
        let enc = encode(s);
        let mut d = huf_new();
        let mut got = Vec::new();
        for &b in &enc {
            let r = huf_feed_b(&mut d, b, Ghost::assume_new(), Tracked::assume_new());
            assert!(r.0 <= 2);
            got.extend_from_slice(&[r.1, r.2][..r.0 as usize]);
        }
        assert!(huf_is_done(&d));
        assert_eq!(Some(got), huffman_decode(&enc).0);
    }
}

/// The budgeted `huffman_decode`, with a fresh budget.
fn huffman_decode(b: &[u8]) -> (Option<Vec<u8>>, ()) {
    (h3::qpack::huffman::huffman_decode_w_b(b, vstd::prelude::Tracked::assume_new()), ())
}
