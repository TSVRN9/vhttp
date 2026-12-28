//! The constants, specs and small lemmas of shell's `sockaddr` that the modules below it read.
#![allow(unused_imports)]
use vstd::prelude::*;

verus! {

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

} // verus!
