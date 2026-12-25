//! What `load` may ask of the allocator, in bytes (row mem-turn-peak): it is counted on a meter of the bytes held (`byteq::live`), and at
//! no moment does it hold more than `m_load` of the two files' lengths. Each fn below it states its own part.
#[cfg(verus_keep_ghost)]
use crate::load::trie::node_sized;
use crate::load::trie::node_size_ok;
#[cfg(verus_keep_ghost)]
use tls::config::cfg_sized;
use tls::config::{cfg_sizes_ok, CFG_ASK};
use vstd::prelude::*;

verus! {

/// The sizes the counts below are stated with.
pub open spec fn sized() -> bool {
    &&& cfg_sized()
    &&& node_sized()
    &&& vstd::layout::size_of::<(u64, u64)>() <= 16
    &&& vstd::layout::size_of::<(usize, usize)>() <= 16
    &&& vstd::layout::size_of::<crate::load::pem::PemBlock>() <= 48
    &&& vstd::layout::size_of::<crate::load::pratt::Node>() <= 48
    &&& vstd::layout::size_of::<crate::load::pratt::Factor>() <= 56
    &&& vstd::layout::size_of::<crate::load::x509::CertInfo>() <= 96
}

/// `sized()` holds, by the compiler's answer: asked before the server boots.
pub fn sizes_ok() -> (r: bool)
    ensures
        r ==> sized(),
{
    cfg_sizes_ok() && node_size_ok() && core::mem::size_of::<(u64, u64)>() <= 16 && core::mem::size_of::<(usize, usize)>() <= 16
        && core::mem::size_of::<crate::load::pem::PemBlock>() <= 48 && core::mem::size_of::<crate::load::pratt::Node>() <= 48
        && core::mem::size_of::<crate::load::pratt::Factor>() <= 56 && core::mem::size_of::<crate::load::x509::CertInfo>() <= 96
}

/// `pem` on `n` octets: the shape, a place for a block and for a line at each octet, and each block's label, text and octets.
pub open spec fn m_pem(n: nat) -> nat {
    68 * n
}

/// `key_x` on a key of `kd` octets and a certificate of its primes of `kc`: the copies, the certificate's positions, nodes and
/// factors, and the integers of the checks, which are given back after each.
pub open spec fn m_key(kd: nat, kc: nat) -> nat {
    8 * kd + 163 * kc + 14_200
}

pub proof fn lemma_m_key(a: nat, b: nat, c: nat, d: nat)
    requires
        a <= c,
        b <= d,
    ensures
        m_key(a, b) <= m_key(c, d),
{
}

/// `load_end` on a chain of `f` octets: its certificates' fields, the names' trie, the configuration's tables.
pub open spec fn m_end(f: nat) -> nat {
    (106 * f + 12 + CFG_ASK) as nat
}

/// `load` on a certificate file of `f` octets and a key file of `k`.
pub open spec fn m_load(f: nat, k: nat) -> nat {
    m_pem(f) + 3 * f + m_pem(k) + 2 * k + m_key(2 * k, 2 * k) + 176 + m_end(f)
}

} // verus!

const _: () = assert!(core::mem::size_of::<(u64, u64)>() <= 16 && core::mem::size_of::<(usize, usize)>() <= 16);
const _: () = assert!(core::mem::size_of::<crate::load::pem::PemBlock>() <= 48);
const _: () = assert!(core::mem::size_of::<crate::load::pratt::Node>() <= 48);
const _: () = assert!(core::mem::size_of::<crate::load::pratt::Factor>() <= 56);
const _: () = assert!(core::mem::size_of::<crate::load::x509::CertInfo>() <= 96);
