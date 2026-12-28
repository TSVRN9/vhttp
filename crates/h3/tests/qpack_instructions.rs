use h3::codes::*;
use h3::qpack::instructions::*;

#[test]
fn b2_rejected() {
    assert_eq!(process_encoder_stream(&[0x3f, 0xbd, 0x01]).0, Err(QPACK_ENCODER_STREAM_ERROR));
    assert_eq!(process_decoder_stream(&[0x84]).0, Err(QPACK_DECODER_STREAM_ERROR));
}

#[test]
fn capacity_zero_ok() {
    assert_eq!(process_encoder_stream(&[0x20]).0, Ok(1));
    assert_eq!(process_encoder_stream(&[]).0, Ok(0));
    assert_eq!(process_encoder_stream(&[0x20, 0x20]).0, Ok(2));
}

/// Set Dynamic Table Capacity (001, a 5-bit prefix; RFC 9204 §4.3.1) with the smallest capacities over the limit of 0
/// this server advertises: the value is inside the prefix byte, so the first byte alone is the error.
#[test]
fn small_capacity_rejected() {
    assert_eq!(process_encoder_stream(&[0x21]).0, Err(QPACK_ENCODER_STREAM_ERROR));
    assert_eq!(process_encoder_stream(&[0x20, 0x21]).0, Err(QPACK_ENCODER_STREAM_ERROR));
    // 30, the largest value inside the prefix; 31 needs the continuation byte
    assert_eq!(process_encoder_stream(&[0x3e]).0, Err(QPACK_ENCODER_STREAM_ERROR));
    assert_eq!(process_encoder_stream(&[0x3f]).0, Ok(0));
    assert_eq!(process_encoder_stream(&[0x3f, 0x00]).0, Err(QPACK_ENCODER_STREAM_ERROR));
}

#[test]
fn partial_kept() {
    assert_eq!(process_encoder_stream(&[0x20, 0x3f]).0, Ok(1));
    assert_eq!(process_decoder_stream(&[0x44, 0x7f, 0x80]).0, Ok(1));
}

#[test]
fn stream_cancel_ok() {
    assert_eq!(process_decoder_stream(&[0x44]).0, Ok(1));
    assert_eq!(process_decoder_stream(&[0x44, 0x7f, 0x01, 0x40]).0, Ok(4));
}

#[test]
fn insert_count_increment_rejected() {
    assert_eq!(process_decoder_stream(&[0x01]).0, Err(QPACK_DECODER_STREAM_ERROR));
    assert_eq!(process_decoder_stream(&[0x44, 0x00]).0, Err(QPACK_DECODER_STREAM_ERROR));
}

#[test]
fn insert_rejected() {
    assert_eq!(process_encoder_stream(&[0xc0, 0x00]).0, Err(QPACK_ENCODER_STREAM_ERROR));
    assert_eq!(process_encoder_stream(&[0x40]).0, Err(QPACK_ENCODER_STREAM_ERROR));
    assert_eq!(process_encoder_stream(&[0x20, 0x80]).0, Err(QPACK_ENCODER_STREAM_ERROR));
}

#[test]
fn duplicate_rejected() {
    assert_eq!(process_encoder_stream(&[0x00]).0, Err(QPACK_ENCODER_STREAM_ERROR));
}

#[test]
fn too_large_rejected() {
    let mut b = vec![0x3f];
    b.extend([0xff; 10]);
    b.push(0x7f);
    assert_eq!(process_encoder_stream(&b).0, Err(QPACK_ENCODER_STREAM_ERROR));
    let mut d = vec![0x7f];
    d.extend([0xff; 10]);
    d.push(0x7f);
    assert_eq!(process_decoder_stream(&d).0, Err(QPACK_DECODER_STREAM_ERROR));
}

/// The budgeted `process_encoder_stream`, with a fresh budget.
fn process_encoder_stream(b: &[u8]) -> (Result<usize, u64>, ()) {
    (h3::qpack::instructions::process_encoder_stream_b(b, vstd::prelude::Tracked::assume_new()), ())
}

/// The budgeted `process_decoder_stream`, with a fresh budget.
fn process_decoder_stream(b: &[u8]) -> (Result<usize, u64>, ()) {
    (h3::qpack::instructions::process_decoder_stream_b(b, vstd::prelude::Tracked::assume_new()), ())
}
