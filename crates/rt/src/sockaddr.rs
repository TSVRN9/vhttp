//! The kernel's socket addresses and `shell::theorem::Addr`'s 19 bytes: family (4 or 6), the address (IPv4 as v4-mapped
//! IPv6), the port big-endian.

/// sizeof(struct sockaddr_in6), the longer of the two.
pub const MAX: usize = 28;

const MAPPED: [u8; 12] = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0xff, 0xff];

/// From a struct sockaddr_in (ip(7)) or sockaddr_in6 (ipv6(7)); `None` for another family.
pub fn to_addr(s: &[u8]) -> Option<[u8; 19]> {
    let mut b = [0u8; 19];
    match u16::from_ne_bytes([*s.first()?, *s.get(1)?]) {
        2 => {
            b[0] = 4;
            b[1..13].copy_from_slice(&MAPPED);
            b[13..17].copy_from_slice(s.get(4..8)?);
        },
        10 => {
            b[0] = 6;
            b[1..17].copy_from_slice(s.get(8..24)?);
        },
        _ => return None,
    }
    b[17..19].copy_from_slice(s.get(2..4)?);
    Some(b)
}

/// The socket address `b` stands for, and its length: 16 (IPv4) or 28 (IPv6, no flow label or scope).
pub fn of_addr(b: &[u8; 19]) -> ([u8; MAX], usize) {
    let mut s = [0u8; MAX];
    s[2..4].copy_from_slice(&b[17..19]);
    if b[0] == 4 && b[1..13] == MAPPED {
        s[0] = 2;
        s[4..8].copy_from_slice(&b[13..17]);
        (s, 16)
    } else {
        s[0] = 10;
        s[8..24].copy_from_slice(&b[1..17]);
        (s, 28)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn addr_round_trips() {
        for (fam, n) in [(4u8, 16), (6, 28)] {
            let mut b = [7u8; 19];
            b[0] = fam;
            b[17] = 1;
            if fam == 4 {
                b[1..13].copy_from_slice(&MAPPED);
            }
            let (s, k) = of_addr(&b);
            assert_eq!(k, n);
            assert_eq!(to_addr(&s[..k]), Some(b));
        }
        assert!(to_addr(&[1, 0]).is_none() && to_addr(&[2, 0, 1]).is_none() && to_addr(&[]).is_none());
    }
}
