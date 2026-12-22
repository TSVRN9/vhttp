//! The kernel's socket addresses and `shell::theorem::Addr`'s 19 bytes: family (4 or 6), the address (IPv4 as v4-mapped
//! IPv6), the port big-endian.
use vstd::prelude::*;

verus! {

/// sizeof(struct sockaddr_in6), the longer of the two.
pub const MAX: usize = 28;

/// `b` holds an IPv4 address: ::ffff:0:0/96 (RFC 4291 §2.5.5.2).
pub open spec fn mapped4(b: Seq<u8>) -> bool { b[0] == 4 && b.subrange(1, 13) =~= seq![0u8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xff, 0xff] }

/// The 19 bytes the program uses for an address: `to_addr` gives no others.
pub open spec fn addr_ok(b: Seq<u8>) -> bool { b.len() == 19 && (mapped4(b) || b[0] == 6) }

/// The struct sockaddr_in (ip(7): family 2 in host order, port, address, 8 zeros) or sockaddr_in6 (ipv6(7): family 10,
/// port, flow label 0, address, scope 0) for `b`.
pub open spec fn sa_of(b: Seq<u8>) -> Seq<u8> {
    if mapped4(b) { seq![2u8, 0, b[17], b[18], b[13], b[14], b[15], b[16], 0, 0, 0, 0, 0, 0, 0, 0] }
    else { seq![10u8, 0, b[17], b[18], 0, 0, 0, 0] + b.subrange(1, 17) + seq![0u8, 0, 0, 0] }
}

/// The address the socket address `s` holds; `None` for another family or one cut short.
pub open spec fn addr_of(s: Seq<u8>) -> Option<Seq<u8>> {
    if s.len() >= 8 && s[0] == 2 && s[1] == 0 {
        Some(seq![4u8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xff, 0xff, s[4], s[5], s[6], s[7], s[2], s[3]])
    } else if s.len() >= 24 && s[0] == 10 && s[1] == 0 {
        Some(seq![6u8] + s.subrange(8, 24) + s.subrange(2, 4))
    } else { None }
}

/// An answer goes to where the request came from.
pub proof fn lemma_round(b: Seq<u8>)
    requires addr_ok(b),
    ensures addr_of(sa_of(b)) == Some(b),
{
    let s = sa_of(b);
    if mapped4(b) {
        assert forall|k: int| 1 <= k < 13 implies b[k] == #[trigger] b.subrange(1, 13)[k - 1] by {}
        assert(b.subrange(1, 13)[0] == b[1] && b.subrange(1, 13)[1] == b[2] && b.subrange(1, 13)[2] == b[3] && b.subrange(1, 13)[3] == b[4]
            && b.subrange(1, 13)[4] == b[5] && b.subrange(1, 13)[5] == b[6] && b.subrange(1, 13)[6] == b[7] && b.subrange(1, 13)[7] == b[8]
            && b.subrange(1, 13)[8] == b[9] && b.subrange(1, 13)[9] == b[10] && b.subrange(1, 13)[10] == b[11] && b.subrange(1, 13)[11] == b[12]);
    }
    assert(addr_of(s)->Some_0 =~= b);
}

pub proof fn lemma_addr_ok(s: Seq<u8>)
    ensures addr_of(s) matches Some(b) ==> addr_ok(b),
{
}

pub fn to_addr(s: &[u8]) -> (r: Option<[u8; 19]>)
    ensures match r { Some(b) => addr_of(s@) == Some(b@), None => addr_of(s@) is None },
{
    if s.len() >= 8 && s[0] == 2 && s[1] == 0 {
        let b = [4u8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xff, 0xff, s[4], s[5], s[6], s[7], s[2], s[3]];
        assert(b@ =~= addr_of(s@)->Some_0);
        Some(b)
    } else if s.len() >= 24 && s[0] == 10 && s[1] == 0 {
        let b = [
            6u8, s[8], s[9], s[10], s[11], s[12], s[13], s[14], s[15], s[16], s[17], s[18], s[19], s[20], s[21], s[22], s[23], s[2], s[3],
        ];
        assert(b@ =~= addr_of(s@)->Some_0);
        Some(b)
    } else {
        None
    }
}

/// The socket address for `b`, and its length: 16 or 28.
pub fn of_addr(b: &[u8; 19]) -> (r: ([u8; MAX], usize))
    ensures r.1 == 16 || r.1 == 28, r.0@.subrange(0, r.1 as int) == sa_of(b@),
{
    let four = b[0] == 4 && b[1] == 0 && b[2] == 0 && b[3] == 0 && b[4] == 0 && b[5] == 0 && b[6] == 0 && b[7] == 0 && b[8] == 0 && b[9] == 0
        && b[10] == 0 && b[11] == 0xff && b[12] == 0xff;
    let r = if four {
        ([2u8, 0, b[17], b[18], b[13], b[14], b[15], b[16], 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], 16)
    } else {
        (
            [
                10u8, 0, b[17], b[18], 0, 0, 0, 0, b[1], b[2], b[3], b[4], b[5], b[6], b[7], b[8], b[9], b[10], b[11], b[12], b[13], b[14], b[15],
                b[16], 0, 0, 0, 0,
            ],
            28,
        )
    };
    proof {
        let t = b@.subrange(1, 13);
        assert(t[0] == b@[1] && t[1] == b@[2] && t[2] == b@[3] && t[3] == b@[4] && t[4] == b@[5] && t[5] == b@[6] && t[6] == b@[7] && t[7] == b@[8]
            && t[8] == b@[9] && t[9] == b@[10] && t[10] == b@[11] && t[11] == b@[12]);
        assert(four == mapped4(b@));
        assert(r.0@.subrange(0, r.1 as int) =~= sa_of(b@));
    }
    r
}

} // verus!
