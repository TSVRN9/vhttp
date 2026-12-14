mod common;

use common::*;
use tls::codes::*;
use tls::hs_machine::Framer;

/// `ty`, uint24 length, `body`.
fn hs(ty: u8, body: &[u8]) -> Vec<u8> {
    let n = body.len();
    let mut v = vec![ty, (n >> 16) as u8, (n >> 8) as u8, n as u8];
    v.extend_from_slice(body);
    v
}

/// Feeds `bytes` until the framer decides; the bytes taken and the verdict (None while undecided).
fn frame(f: &mut Framer, bytes: &[u8], ty: u8) -> (usize, Option<Result<usize, u64>>) {
    for (i, b) in bytes.iter().enumerate() {
        f.step(*b, ty);
        if f.decided(ty) {
            return (i + 1, Some(f.read(ty)));
        }
    }
    (bytes.len(), None)
}

#[test]
fn a2_byte_by_byte() {
    let mut f = Framer::new();
    for (i, b) in A2_CH.iter().enumerate() {
        let (_, got) = frame(&mut f, &[*b], HT_CLIENT_HELLO);
        if i + 1 < A2_CH.len() {
            assert_eq!(got, None, "byte {}", i + 1);
        } else {
            assert_eq!(got, Some(Ok(A2_CH.len())));
        }
    }
}

#[test]
fn curl_ch_any_chunking() {
    let sevens: Vec<&[u8]> = CURL_CH.chunks(7).collect();
    assert_eq!(sevens.len(), 219);
    let splits: Vec<Vec<&[u8]>> = vec![
        vec![CURL_CH],
        vec![&CURL_CH[..1200], &CURL_CH[1200..]],
        sevens,
        vec![&CURL_CH[..1531], &CURL_CH[1531..]],
    ];
    for chunks in splits {
        let mut f = Framer::new();
        let last = chunks.len() - 1;
        for (i, c) in chunks.iter().enumerate() {
            let (n, got) = frame(&mut f, c, HT_CLIENT_HELLO);
            assert_eq!(n, c.len());
            if i < last {
                assert_eq!(got, None);
            } else {
                assert_eq!(got, Some(Ok(CURL_CH.len())));
            }
        }
    }
}

#[test]
fn two_coalesced() {
    let a = hs(1, &[0xaa; 3]);
    let both = [a.clone(), hs(1, &[])].concat();
    let mut f = Framer::new();
    let (n, got) = frame(&mut f, &both, 1);
    assert_eq!((n, got), (7, Some(Ok(7))));
    let mut f = Framer::new();
    assert_eq!(frame(&mut f, &both[n..], 1), (4, Some(Ok(4))));
}

#[test]
fn wrong_type_first_byte() {
    let mut f = Framer::new();
    assert_eq!(frame(&mut f, &[0x02], 1), (1, Some(Err(0x10a))));
    assert_eq!(f.read(1), Err(0x10a), "a decided framer keeps its verdict");
    let mut f = Framer::new();
    assert_eq!(frame(&mut f, &[0x18], 20), (1, Some(Err(0x10a))));
}

#[test]
fn length_cap() {
    for (hdr, want) in [
        ([1, 0x01, 0x00, 0x00], None),
        ([1, 0x01, 0x00, 0x01], Some(Err(0x0d))),
        ([1, 0xff, 0xff, 0xff], Some(Err(0x0d))),
    ] {
        let mut f = Framer::new();
        assert_eq!(frame(&mut f, &hdr, 1).1, want, "{:02x?}", hdr);
    }
    let mut f = Framer::new();
    let _ = frame(&mut f, &[1, 0x01, 0x00, 0x00], 1);
    assert_eq!(frame(&mut f, &vec![0x5a; 1 << 16], 1), (1 << 16, Some(Ok(65540))));
}

#[test]
fn empty_body() {
    let mut f = Framer::new();
    assert_eq!(frame(&mut f, &[20, 0, 0, 0], 20), (4, Some(Ok(4))));
}
