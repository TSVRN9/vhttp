//! The kernel's socket addresses (Linux `sockaddr_in`, `sockaddr_in6`; ip(7), ipv6(7)) and `Addr`: which bytes a
//! system call gets for an address, and which address the bytes a system call left name. The two undo each other
//! (`lemma_sockaddr_back`, `lemma_ctl_back`), so a datagram is answered to the address it came from, from the address it
//! went to (`shell::host`'s `recv` and `send` say that these bytes are the calls').
use vstd::prelude::*;

use crate::sys::{CTL_MAX, SA_MAX};
use byteq::budget::{tick, Budget};

verus! {

/// `Addr`'s bytes are an address: family 6, or family 4 with the address v4-mapped (RFC 4291 §2.5.5.2).
pub open spec fn addr_shape(a: Seq<u8>) -> bool {
    &&& a.len() == 19
    &&& a[0] == 6 || (a[0] == 4 && a.subrange(1, 13) == v4_prefix())
}

pub open spec fn v4_prefix() -> Seq<u8> {
    seq![0u8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 255, 255]
}

/// No link.
pub open spec fn no_link() -> Seq<u8> {
    seq![0u8, 0, 0, 0]  // rfc-quantity: seq!: POSIX.1 bind: the zero sin6_scope_id of the sockaddr, no interface
}

/// `sockaddr_in` for family 4 (family, port, address, 8 zeros), else `sockaddr_in6` (family, port, no flow label,
/// address, scope).
pub open spec fn sockaddr_bytes(a: Seq<u8>, link: Seq<u8>) -> Seq<u8> {
    if a[0] == 4 {
        seq![2u8, 0, a[17], a[18], a[13], a[14], a[15], a[16], 0, 0, 0, 0, 0, 0, 0, 0]  // rfc-quantity: seq!: POSIX.1 bind: the bytes of a sockaddr_in, its members in order
    } else {
        seq![10u8, 0, a[17], a[18], 0, 0, 0, 0] + a.subrange(1, 17) + link  // rfc-quantity: seq!: POSIX.1 bind: the bytes of a sockaddr_in6, its members in order
    }
}

/// The address and the link the bytes `s` name; `None` for any other family or a cut address.
pub open spec fn sockaddr_addr(s: Seq<u8>) -> Option<(Seq<u8>, Seq<u8>)> {
    if s.len() >= 16 && s[0] == 2 && s[1] == 0 {
        Some((seq![4u8] + v4_prefix() + s.subrange(4, 8) + s.subrange(2, 4), no_link()))
    } else if s.len() >= 28 && s[0] == 10 && s[1] == 0 {
        Some((seq![6u8] + s.subrange(8, 24) + s.subrange(2, 4), s.subrange(24, 28)))
    } else {
        None
    }
}

/// What the kernel gave is what it gets back, but for the flow label (which the server does not echo, RFC 9000 §9.7) and
/// `sockaddr_in`'s padding.
pub proof fn lemma_sockaddr_back(s: Seq<u8>)
    requires
        sockaddr_addr(s) is Some,
    ensures
        ({
            let (a, link) = sockaddr_addr(s)->Some_0;
            let b = sockaddr_bytes(a, link);
            &&& addr_shape(a)
            &&& s[0] == 2 ==> b.take(8) == s.take(8)
            &&& s[0] == 10 ==> b.take(4) == s.take(4) && b.skip(8) == s.subrange(8, 28)
        }),
{
    let (a, link) = sockaddr_addr(s)->Some_0;
    let b = sockaddr_bytes(a, link);
    if s[0] == 2 {
        assert(a.subrange(1, 13) =~= v4_prefix());
        assert(b.take(8) =~= s.take(8));
    } else {
        assert(b.take(4) =~= s.take(4));
        assert(b.skip(8) =~= s.subrange(8, 28));
    }
}

/// `sockaddr_bytes` at the front of a buffer, and its length.
pub fn sockaddr_of(b: &[u8; 19], l: &[u8; 4]) -> (r: ([u8; SA_MAX], usize))
    ensures
        r.1 <= SA_MAX,
        r.0@.take(r.1 as int) == sockaddr_bytes(b@, l@),
{
    if b[0] == 4 {
        let s: [u8; 28] = [
            2, 0, b[17], b[18], b[13], b[14], b[15], b[16], 0, 0, 0, 0, 0, 0,
            0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        ];
        assert(s@.take(16) =~= sockaddr_bytes(b@, l@));
        (s, 16)
    } else {
        let s: [u8; 28] = [
            10, 0, b[17], b[18], 0, 0, 0, 0, b[1], b[2], b[3], b[4], b[5], b[6],
            b[7], b[8], b[9], b[10], b[11], b[12], b[13], b[14], b[15], b[16], l[0], l[1], l[2], l[3],
        ];
        assert(s@.take(28) =~= sockaddr_bytes(b@, l@));
        (s, 28)
    }
}

/// `sockaddr_addr` of the first `len` bytes the kernel left in `s`; a longer `len` than the buffer is a cut address.
pub fn addr_from(s: &[u8; SA_MAX], len: usize) -> (r: Option<([u8; 19], [u8; 4])>)
    ensures
        r matches Some(a) ==> len <= SA_MAX && sockaddr_addr(s@.take(len as int)) == Some((a.0@, a.1@)),
        r is None ==> len > SA_MAX || sockaddr_addr(s@.take(len as int)) is None,
{
    if len > SA_MAX {
        return None;
    }
    let ghost t = s@.take(len as int);
    if len >= 16 && s[0] == 2 && s[1] == 0 {
        let b: [u8; 19] = [4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 255, 255, s[4], s[5], s[6], s[7], s[2], s[3]];
        let l: [u8; 4] = [0, 0, 0, 0];
        assert(b@ =~= sockaddr_addr(t)->Some_0.0);
        assert(l@ =~= no_link());
        Some((b, l))
    } else if len >= 28 && s[0] == 10 && s[1] == 0 {
        let b: [u8; 19] = [
            6, s[8], s[9], s[10], s[11], s[12], s[13], s[14], s[15], s[16],
            s[17], s[18], s[19], s[20], s[21], s[22], s[23], s[2], s[3],
        ];
        let l: [u8; 4] = [s[24], s[25], s[26], s[27]];
        assert(b@ =~= sockaddr_addr(t)->Some_0.0);
        assert(l@ =~= t.subrange(24, 28));
        Some((b, l))
    } else {
        None
    }
}

// The control message that carries the server's own address of a datagram (ip(7) IP_PKTINFO, ipv6(7) IPV6_PKTINFO,
// cmsg(3)): a 16-byte header (length, level, type), then `in_pktinfo` (interface, local address, destination) or
// `in6_pktinfo` (address, interface). An IPv6 socket has the second for its IPv4 peers too, the address mapped.

pub open spec fn pktinfo4() -> Seq<u8> {
    seq![28u8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0]
}

pub open spec fn pktinfo6() -> Seq<u8> {
    seq![36u8, 0, 0, 0, 0, 0, 0, 0, 41, 0, 0, 0, 50, 0, 0, 0]
}

/// The server's address in the control message `c`.
pub open spec fn ctl_local(c: Seq<u8>) -> Option<Seq<u8>> {
    if c.len() >= 28 && c.take(16) == pktinfo4() {
        Some(v4_prefix() + c.subrange(20, 24))
    } else if c.len() >= 36 && c.take(16) == pktinfo6() {
        Some(c.subrange(16, 32))
    } else {
        None
    }
}

/// The control message that sends from `local`, for a peer of family 4 or 6; the interface is the route's.
pub open spec fn ctl_bytes(v4: bool, local: Seq<u8>) -> Seq<u8> {
    if v4 {
        pktinfo4() + no_link() + local.subrange(12, 16) + no_link()
    } else {
        pktinfo6() + local + no_link()
    }
}

/// An answer's control message names the address of the datagram's.
pub proof fn lemma_ctl_back(v4: bool, local: Seq<u8>)
    requires
        local.len() == 16,
        v4 ==> local.take(12) == v4_prefix(),
    ensures
        ctl_local(ctl_bytes(v4, local)) == Some(local),
{
    let c = ctl_bytes(v4, local);
    if v4 {
        assert(c.take(16) =~= pktinfo4());
        assert(local =~= local.take(12) + local.subrange(12, 16));
        assert(c.subrange(20, 24) =~= local.subrange(12, 16));
    } else {
        assert(c.take(16) =~= pktinfo6());
        assert(c.take(16)[0] == 36u8 && pktinfo4()[0] == 28u8);
        assert(c.subrange(16, 32) =~= local);
    }
}

fn starts(c: &[u8; CTL_MAX], h: &[u8; 16], Tracked(b): Tracked<&mut Budget>) -> (r: bool)
    requires
        old(b).n() >= 16,
    ensures
        old(b).n() - final(b).n() <= 16,
        r == (c@.take(16) == h@),
{
    let mut i: usize = 0;
    while i < 16
        invariant
            i <= 16,
            c@.take(i as int) =~= h@.take(i as int),
            b.n() >= 16 - i,
            old(b).n() - b.n() == i,
        decreases 16 - i,
    {
        tick(Tracked(b), 1);
        if c[i] != h[i] {
            assert(c@.take(16)[i as int] != h@[i as int]);
            return false;
        }
        assert(c@.take(i + 1) =~= h@.take(i + 1));
        i += 1;
    }
    assert(h@.take(16) =~= h@);
    true
}

/// `ctl_local` of the first `len` bytes the kernel left in `c`.
pub fn local_from(c: &[u8; CTL_MAX], len: usize, Tracked(b): Tracked<&mut Budget>) -> (r: Option<[u8; 16]>)
    requires
        old(b).n() >= 32,
    ensures
        old(b).n() - final(b).n() <= 32,
        r matches Some(a) ==> len <= CTL_MAX && ctl_local(c@.take(len as int)) == Some(a@),
        r is None ==> len > CTL_MAX || ctl_local(c@.take(len as int)) is None,
{
    if len > CTL_MAX || len < 28 {
        return None;
    }
    let ghost t = c@.take(len as int);
    assert(t.take(16) =~= c@.take(16));
    let h4: [u8; 16] = [28, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0];
    let h6: [u8; 16] = [36, 0, 0, 0, 0, 0, 0, 0, 41, 0, 0, 0, 50, 0, 0, 0];
    assert(h4@ =~= pktinfo4());
    assert(h6@ =~= pktinfo6());
    if starts(c, &h4, Tracked(b)) {
        let a: [u8; 16] = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 255, 255, c[20], c[21], c[22], c[23]];
        assert(a@ =~= ctl_local(t)->Some_0);
        Some(a)
    } else if len >= 36 && starts(c, &h6, Tracked(b)) {
        let a: [u8; 16] = [
            c[16], c[17], c[18], c[19], c[20], c[21], c[22], c[23],
            c[24], c[25], c[26], c[27], c[28], c[29], c[30], c[31],
        ];
        assert(a@ =~= ctl_local(t)->Some_0);
        Some(a)
    } else {
        None
    }
}

/// `ctl_bytes` at the front of a buffer, and its length.
pub fn ctl_of(v4: bool, l: &[u8; 16]) -> (r: ([u8; CTL_MAX], usize))
    ensures
        r.1 <= CTL_MAX,
        r.0@.take(r.1 as int) == ctl_bytes(v4, l@),
{
    if v4 {
        let c: [u8; 40] = [
            28, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0,
            l[12], l[13], l[14], l[15], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        ];
        assert(c@.take(28) =~= ctl_bytes(v4, l@));
        (c, 28)
    } else {
        let c: [u8; 40] = [
            36, 0, 0, 0, 0, 0, 0, 0, 41, 0, 0, 0, 50, 0, 0, 0,
            l[0], l[1], l[2], l[3], l[4], l[5], l[6], l[7], l[8], l[9], l[10], l[11], l[12], l[13], l[14], l[15],
            0, 0, 0, 0, 0, 0, 0, 0,
        ];
        assert(c@.take(36) =~= ctl_bytes(v4, l@));
        (c, 36)
    }
}

} // verus!
