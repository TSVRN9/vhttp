use vstd::prelude::Tracked;
use quic::codes::CRYPTO_BUFFER_EXCEEDED;
use quic::crypto_stream::*;
use quic::CapVec;

/// Requested bytes, per thread: the cost tests below count, never time (9b2 Task 8 ruling).
struct Counting;

thread_local! {
    static BYTES: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

unsafe impl std::alloc::GlobalAlloc for Counting {
    unsafe fn alloc(&self, l: std::alloc::Layout) -> *mut u8 {
        let _ = BYTES.try_with(|b| b.set(b.get() + l.size()));
        std::alloc::System.alloc(l)
    }
    unsafe fn realloc(&self, p: *mut u8, l: std::alloc::Layout, n: usize) -> *mut u8 {
        let _ = BYTES.try_with(|b| b.set(b.get() + n));
        std::alloc::System.realloc(p, l, n)
    }
    unsafe fn dealloc(&self, p: *mut u8, l: std::alloc::Layout) {
        std::alloc::System.dealloc(p, l)
    }
}

#[global_allocator]
static ALLOC: Counting = Counting;

fn allocated() -> usize {
    BYTES.with(|b| b.get())
}

/// Reads every unread in-order byte, into an exact buffer.
fn read(c: &mut CryptoStream) -> Vec<u8> {
    let u = c.unread();
    let mut out = CapVec::new(u as usize);
    c.read(u, &mut out, Tracked::assume_new());
    out.into_vec()
}

/// D6: in-order bytes stay in the store until read, and a read takes at most `max` of them.
#[test]
fn crypto_lazy_read_bounded() {
    let mut c = CryptoStream::new();
    let d: Vec<u8> = (0..16384u32).map(|i| i as u8).collect();
    assert_eq!(c.on_crypto(0, &d), Ok(()));
    assert_eq!(c.unread(), 16384);
    let mut out = CapVec::new(100);
    c.read(100, &mut out, Tracked::assume_new());
    assert_eq!(out.into_vec(), d[..100].to_vec());
    assert_eq!(c.unread(), 16284);
    assert_eq!(c.start(), 100);
    assert_eq!(read(&mut c), d[100..].to_vec());
}

/// `retire` moves the store to the teardown slot; `free_some` empties it a bounded piece at a time.
#[test]
fn crypto_retire_then_free() {
    let mut c = CryptoStream::new();
    assert_eq!(c.on_crypto(0, &[1; 5000]), Ok(()));
    assert_eq!(c.on_crypto(6000, &[2; 5000]), Ok(()));
    c.retire(Tracked::assume_new());
    assert_eq!(c.unread(), 0);
    assert_eq!(c.start(), 11000);
    assert_eq!(c.end(), 11000);
    assert_eq!(c.capacities().0, 0);
    assert!(c.has_td());
    let mut n = 0;
    while c.has_td() {
        let _ = c.free_some(Tracked::assume_new());
        n += 1;
    }
    assert!(n >= 1);
    assert_eq!(c.capacities(), (0, 0));
    // Retiring again onto an empty store moves nothing.
    c.retire(Tracked::assume_new());
    assert!(!c.has_td());
}

#[test]
fn crypto_reorder_4096() {
    let mut c = CryptoStream::new();
    assert_eq!(c.on_crypto(1, &[0x11; 4095]), Ok(()));
    assert_eq!(read(&mut c), b"");
    assert_eq!(c.on_crypto(0, &[0x10]), Ok(()));
    let mut want = vec![0x10];
    want.extend_from_slice(&[0x11; 4095]);
    assert_eq!(read(&mut c), want);
}

#[test]
fn crypto_limit() {
    assert_eq!(CryptoStream::new().on_crypto(1, &[1; 16384]), Ok(()));
    assert_eq!(CryptoStream::new().on_crypto(1, &[1; 16385]), Err(CRYPTO_BUFFER_EXCEEDED));
    let mut c = CryptoStream::new();
    assert_eq!(c.on_crypto(0, &[0; 100]), Ok(()));
    assert_eq!(read(&mut c).len(), 100);
    assert_eq!(c.on_crypto(101, &[1; 16383]), Ok(()));
    assert_eq!(c.on_crypto(20000, &[1]), Ok(()));
    assert_eq!(c.on_crypto(20001, &[1]), Err(CRYPTO_BUFFER_EXCEEDED));
}

#[test]
fn crypto_empty_past_window_ok() {
    let mut c = CryptoStream::new();
    assert_eq!(c.on_crypto(16385, &[]), Ok(()));
    assert_eq!(c.on_crypto(1 << 40, &[]), Ok(()));
    assert_eq!(c.end(), 0);
    assert_eq!(c.on_crypto(1, &[1; 16385]), Err(CRYPTO_BUFFER_EXCEEDED));
}

#[test]
fn crypto_empty_keeps_end() {
    let mut c = CryptoStream::new();
    assert_eq!(c.on_crypto(0, &[1; 10]), Ok(()));
    assert_eq!(c.on_crypto(100, &[]), Ok(()));
    assert_eq!(c.end(), 10);
    assert_eq!(read(&mut c), [1; 10]);
    assert_eq!(c.end(), 10);
}

/// The out-of-order bytes are counted wherever past the contiguous end they lie (RFC 9000 §7.5); FLOOR-R2: the
/// unread in-order bytes count against `MAX_CRYPTO_HELD`, not the out-of-order limit.
#[test]
fn crypto_window_from_contiguous() {
    let mut c = CryptoStream::new();
    assert_eq!(c.on_crypto(0, &[1; 13000]), Ok(()));
    assert_eq!(c.on_crypto(16000, &[2; 500]), Ok(()));
    assert_eq!(c.end(), 16500);
    assert_eq!(c.on_crypto(20000, &[3; 2884]), Ok(()));
    assert_eq!(c.on_crypto(40000, &[3; 13000]), Ok(()));
    assert_eq!(c.on_crypto(60000, &[3]), Err(CRYPTO_BUFFER_EXCEEDED));
    assert_eq!(read(&mut c).len(), 13000);
    assert_eq!(c.on_crypto(60000, &[3]), Err(CRYPTO_BUFFER_EXCEEDED));
}

#[test]
fn crypto_duplicate() {
    let mut c = CryptoStream::new();
    let d: Vec<u8> = (1..=10).collect();
    assert_eq!(c.on_crypto(0, &d), Ok(()));
    assert_eq!(read(&mut c), d);
    assert_eq!(c.on_crypto(0, &d), Ok(()));
    assert_eq!(read(&mut c), b"");
    assert_eq!(c.on_crypto(5, &[6, 7, 8, 9, 10, 11]), Ok(()));
    assert_eq!(read(&mut c), [11]);
}

#[test]
fn crypto_tail_then_in_order() {
    // Reviewer's pattern: a far byte pins a 16 KiB buffer, then 1-byte frames arrive in
    // order, each followed by a read. Each read must not copy the buffered tail: counted, not
    // timed (a tail copy allocates a tail-sized buffer; the work is `read`'s proved cost, D6).
    let mut c = CryptoStream::new();
    assert_eq!(c.on_crypto(16383, &[0xff]), Ok(()));
    let mut worst = 0;
    for off in 0..16382u64 {
        let a0 = allocated();
        assert_eq!(c.on_crypto(off, &[off as u8]), Ok(()));
        assert_eq!(read(&mut c), [off as u8]);
        worst = worst.max(allocated() - a0);
    }
    assert_eq!(c.on_crypto(16382, &[0xfe]), Ok(()));
    assert_eq!(read(&mut c), [0xfe, 0xff]);
    assert!(worst <= 4096, "a 1-byte frame and its read requested {worst} bytes");
}

/// RFC 9000 §7.5's floor counts bytes held: one byte far past the contiguous end is one byte.
#[test]
fn crypto_far_single_byte_ok() {
    let mut c = CryptoStream::new();
    assert_eq!(c.on_crypto(20000, &[7]), Ok(()));
    assert_eq!(c.end(), 20001);
    assert_eq!(read(&mut c), b"");
    // CMEM-R2b: in-order bytes count until read, so the gap fills in two reads.
    assert_eq!(c.on_crypto(0, &[1; 16383]), Ok(()));
    assert_eq!(read(&mut c), vec![1; 16383]);
    assert_eq!(c.on_crypto(16383, &[1; 3617]), Ok(()));
    let mut want = vec![1; 3617];
    want.push(7);
    assert_eq!(read(&mut c), want);
}

/// The frame taking the held out-of-order bytes from 16384 to 16385 is refused; the one before
/// it is not, whatever the gaps between them.
#[test]
fn crypto_held_bytes_limit() {
    let mut c = CryptoStream::new();
    assert_eq!(c.on_crypto(1, &[1; 8192]), Ok(()));
    assert_eq!(c.on_crypto(100_000, &[2; 8191]), Ok(()));
    assert_eq!(c.on_crypto(1 << 40, &[3]), Ok(()));
    assert_eq!(c.on_crypto((1 << 40) + 10, &[4]), Err(CRYPTO_BUFFER_EXCEEDED));
    // FLOOR-R2: bytes that become in-order count against `MAX_CRYPTO_HELD` until read.
    assert_eq!(c.on_crypto(0, &[0]), Ok(()));
    let mut h = CryptoStream::new();
    assert_eq!(h.on_crypto(0, &[0; 81919]), Ok(()));
    assert_eq!(h.on_crypto(81919, &[0]), Err(CRYPTO_BUFFER_EXCEEDED));
}

/// 4096 disjoint runs are held; a 4097th is refused, and a frame joining two runs frees one.
#[test]
fn crypto_range_limit() {
    let mut c = CryptoStream::new();
    for k in 0..4096u64 {
        assert_eq!(c.on_crypto(2 + 2 * k, &[k as u8]), Ok(()));
    }
    assert_eq!(c.on_crypto(2 + 2 * 4096, &[0]), Err(CRYPTO_BUFFER_EXCEEDED));
    assert_eq!(c.on_crypto(3, &[0]), Ok(()));
    assert_eq!(c.on_crypto(2 + 2 * 4096, &[0]), Ok(()));
}

/// The same out-of-order frame twice holds its bytes once.
#[test]
fn crypto_dup_ooo_not_double_counted() {
    let mut c = CryptoStream::new();
    assert_eq!(c.on_crypto(1, &[1; 10000]), Ok(()));
    assert_eq!(c.on_crypto(1, &[1; 10000]), Ok(()));
    assert_eq!(c.on_crypto(20000, &[2; 6384]), Ok(()));
    assert_eq!(c.on_crypto(30000, &[3]), Err(CRYPTO_BUFFER_EXCEEDED));
}

/// The out-of-order store's allocation stays bounded at the limits: 4096 one-byte runs take
/// at most twice their slots plus their bytes (Verus models lengths only, TRUSTED.md).
#[test]
fn crypto_ooo_capacity_bounded() {
    let mut c = CryptoStream::new();
    for k in 0..4096u64 {
        assert_eq!(c.on_crypto(2 + 2 * k, &[1]), Ok(()));
    }
    let slot = std::mem::size_of::<(u64, Vec<u8>)>();
    assert!(c.capacities().0 <= 2 * 4096 * slot + 4096, "{:?}", c.capacities());
}
