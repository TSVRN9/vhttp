//! The kernel's socket addresses (Linux `sockaddr_in`, `sockaddr_in6`; ip(7), ipv6(7)) and `Addr`: which bytes a
//! system call gets for an address, and which address the bytes a system call left name. The two undo each other
//! (`lemma_sockaddr_back`), so a datagram is answered to the address it came from.
use vstd::prelude::*;

use crate::sys::SA_MAX;
use crate::theorem::Addr;

verus! {

/// `Addr`'s bytes are an address: family 6, or family 4 with the address v4-mapped (RFC 4291 §2.5.5.2).
pub open spec fn addr_shape(a: Seq<u8>) -> bool {
    &&& a.len() == 19
    &&& a[0] == 6 || (a[0] == 4 && a.subrange(1, 13) == v4_prefix())
}

pub open spec fn v4_prefix() -> Seq<u8> {
    seq![0u8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 255, 255]
}

/// `sockaddr_in` for family 4 (family, port, address, 8 zeros), else `sockaddr_in6` (family, port, no flow label,
/// address, no scope).
pub open spec fn sockaddr_bytes(a: Seq<u8>) -> Seq<u8> {
    if a[0] == 4 {
        seq![2u8, 0, a[17], a[18], a[13], a[14], a[15], a[16], 0, 0, 0, 0, 0, 0, 0, 0]
    } else {
        seq![10u8, 0, a[17], a[18], 0, 0, 0, 0] + a.subrange(1, 17) + seq![0u8, 0, 0, 0]
    }
}

/// The address the bytes `s` name; `None` for any other family or a cut address.
pub open spec fn sockaddr_addr(s: Seq<u8>) -> Option<Seq<u8>> {
    if s.len() >= 16 && s[0] == 2 && s[1] == 0 {
        Some(seq![4u8] + v4_prefix() + s.subrange(4, 8) + s.subrange(2, 4))
    } else if s.len() >= 28 && s[0] == 10 && s[1] == 0 {
        Some(seq![6u8] + s.subrange(8, 24) + s.subrange(2, 4))
    } else {
        None
    }
}

pub proof fn lemma_sockaddr_back(a: Seq<u8>)
    requires
        addr_shape(a),
    ensures
        sockaddr_addr(sockaddr_bytes(a)) == Some(a),
{
    let s = sockaddr_bytes(a);
    let b = sockaddr_addr(s)->Some_0;
    if a[0] == 4 {
        assert forall|i: int| 1 <= i < 13 implies a[i] == v4_prefix()[i - 1] by {
            assert(a.subrange(1, 13)[i - 1] == a[i]);
        }
    }
    assert(b =~= a);
}

/// `sockaddr_bytes(a@)` at the front of a buffer, and its length.
pub fn sockaddr_of(a: &Addr) -> (r: ([u8; SA_MAX], usize))
    ensures
        r.1 <= SA_MAX,
        r.0@.take(r.1 as int) == sockaddr_bytes(a.b@),
        addr_shape(a.b@) ==> sockaddr_addr(r.0@.take(r.1 as int)) == Some(a.b@),
{
    proof {
        if addr_shape(a.b@) {
            lemma_sockaddr_back(a.b@);
        }
    }
    let b = &a.b;
    if b[0] == 4 {
        let s: [u8; 28] = [
            2, 0, b[17], b[18], b[13], b[14], b[15], b[16], 0, 0, 0, 0, 0, 0,
            0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        ];
        assert(s@.take(16) =~= sockaddr_bytes(a.b@));
        (s, 16)
    } else {
        let s: [u8; 28] = [
            10, 0, b[17], b[18], 0, 0, 0, 0, b[1], b[2], b[3], b[4], b[5], b[6],
            b[7], b[8], b[9], b[10], b[11], b[12], b[13], b[14], b[15], b[16], 0, 0, 0, 0,
        ];
        assert(s@.take(28) =~= sockaddr_bytes(a.b@));
        (s, 28)
    }
}

/// `sockaddr_addr` of the first `len` bytes the kernel left in `s`; a longer `len` than the buffer is a cut address.
pub fn addr_from(s: &[u8; SA_MAX], len: usize) -> (r: Option<Addr>)
    ensures
        r matches Some(a) ==> addr_shape(a.b@) && len <= SA_MAX && sockaddr_addr(s@.take(len as int)) == Some(a.b@),
        r is None ==> len > SA_MAX || sockaddr_addr(s@.take(len as int)) is None,
{
    if len > SA_MAX {
        return None;
    }
    let ghost t = s@.take(len as int);
    if len >= 16 && s[0] == 2 && s[1] == 0 {
        let b: [u8; 19] = [4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 255, 255, s[4], s[5], s[6], s[7], s[2], s[3]];
        assert(b@ =~= sockaddr_addr(t)->Some_0);
        assert(b@.subrange(1, 13) =~= v4_prefix());
        Some(Addr { b })
    } else if len >= 28 && s[0] == 10 && s[1] == 0 {
        let b: [u8; 19] = [
            6, s[8], s[9], s[10], s[11], s[12], s[13], s[14], s[15], s[16],
            s[17], s[18], s[19], s[20], s[21], s[22], s[23], s[2], s[3],
        ];
        assert(b@ =~= sockaddr_addr(t)->Some_0);
        Some(Addr { b })
    } else {
        None
    }
}

} // verus!
