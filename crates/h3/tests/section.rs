//! `qpack::section` sanity checks (rule 10: tests carry no claim): the record and slot sizes its requested bytes are
//! stated with.
use byteq::capvec::{CapVec, Slot};
use h3::qpack::section::*;

#[test]
fn record_sizes_are_what_section_states() {
    assert!(std::mem::size_of::<LineRec>() <= LINE_REC_BYTES);
    assert!(std::mem::size_of::<Slot<CapVec<LineRec>>>() <= CHUNKS_SLOT_BYTES);
}

use h3::qpack::field_section::*;
use h3::qpack::section_dec::*;
use vstd::prelude::*;

fn bytes_of(s: &Section, i: usize, name: bool) -> Vec<u8> {
    let n = if name { s.name_len(i) } else { s.value_len(i) };
    let mut out = Vec::new();
    while out.len() < n {
        let p = if name { s.name_piece(i, out.len()) } else { &[s.value_byte(i, out.len())] };
        out.extend_from_slice(p);
    }
    out
}

/// Feeds `p` in chunks of `k` bytes and checks the result against the whole-buffer decoder.
fn check(p: &[u8], k: usize) {
    let want = decode_field_section_bounded(p, 32768).0;
    let mut d = SectionDec::new();
    for c in p.chunks(k.max(1)) {
        d.step_b(c, Tracked::assume_new());
    }
    match (d.finish(Tracked::assume_new()), want) {
        (Ok(s), Ok(v)) => {
            assert_eq!(s.len(), v.len());
            for (i, f) in v.iter().enumerate() {
                assert_eq!(bytes_of(&s, i, true), f.name);
                assert_eq!(bytes_of(&s, i, false), f.value);
            }
        },
        (Err(a), Err(b)) => assert_eq!(a, b),
        (a, b) => panic!("decoder and whole-buffer decode disagree: {:?} vs {:?}", a.is_ok(), b.is_ok()),
    }
}

fn sections() -> Vec<Vec<u8>> {
    let www = [0xf1u8, 0xe3, 0xc2, 0xe5, 0xf2, 0x3a, 0x6b, 0xa0, 0xab, 0x90, 0xf4, 0xff];
    let ck = [0x25u8, 0xa8, 0x49, 0xe9, 0x5b, 0xa9, 0x7d, 0x7f];
    let cv = [0x25u8, 0xa8, 0x49, 0xe9, 0x5b, 0xb8, 0xe8, 0xb4, 0xbf];
    let mut a = vec![0x00, 0x00, 0xd1, 0x50, 0x8c];
    a.extend_from_slice(&www);
    a.extend_from_slice(&[0x2f, 0x01]);
    a.extend_from_slice(&ck);
    a.push(0x89);
    a.extend_from_slice(&cv);
    a.extend_from_slice(&[0xc4]); // content-length: 0
    a.extend_from_slice(&[0x23, b'a', b'-', b'b', 0x03, b'x', b'y', b'z']);
    let mut fields = vec![FieldLine { name: b":method".to_vec(), value: b"GET".to_vec() }];
    fields.push(FieldLine { name: b"content-length".to_vec(), value: b"12".to_vec() });
    fields.push(FieldLine { name: b"x-long".to_vec(), value: vec![b'q'; 300] });
    let mut enc = Vec::new();
    encode_field_section(&fields, &mut enc);
    let mut big = vec![0x00, 0x00, 0x27, 0x01];
    big.extend(std::iter::repeat(b'n').take(8));
    big.extend_from_slice(&[0x7f, 0x81, 0xff, 0x03]); // value length 127 + 0x1ff + 0x180: over the budget
    big.extend(std::iter::repeat(b'v').take(70000));
    vec![
        a.clone(),
        enc,
        big,
        a[..a.len() - 1].to_vec(),
        vec![0x00],
        vec![0x01, 0x00],
        vec![0x00, 0x80, 0xd1],
        vec![0x00, 0x00, 0x80],
        vec![0x00, 0x00, 0xff, 0x64],
        vec![0x00, 0x00, 0x2a, 0xff],
        vec![0x00, 0x00, 0x00],
        vec![],
    ]
}

#[test]
fn decoder_agrees_with_whole_buffer_decode() {
    for p in sections() {
        for k in [1, 2, 3, 7, 64, p.len()] {
            check(&p, k);
        }
    }
}

/// The budgeted `decode_field_section_bounded`, with a fresh budget.
fn decode_field_section_bounded(b: &[u8], budget: u64) -> (Result<Vec<h3::qpack::field_section::FieldLine>, h3::qpack::field_section::BoundedError>, ()) {
    (h3::qpack::field_section::decode_field_section_bounded_b(b, budget, vstd::prelude::Tracked::assume_new()), ())
}
