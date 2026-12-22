#![allow(unused_braces)]
// The `ct::` tool attributes (labels read by ctmir) are in every build. Verus and the shipped config (.cargo/shipped.toml)
// enable `register_tool` themselves (both set `verus_keep_ghost`); a plain build enables it here.
#![cfg_attr(not(verus_keep_ghost), feature(register_tool))]
#![register_tool(ct)]
// `#[optimize(none)]` on crate::ct::declassify keeps its calls in the object code (see there).
#![feature(optimize_attribute)]
// The proofs hold for any width; what they are about (P-MIR, the binary audit) is 64-bit.
#[cfg(not(target_pointer_width = "64"))]
compile_error!("crypto requires a 64-bit pointer width (the binary CT audit and P-MIR's model are x86-64)");
pub mod aes;
mod bignum;
pub mod bytes;
pub(crate) mod ct;
#[cfg(ct_negative)]
pub mod ct_negative;
pub mod ecdsa;
pub mod gcm;
pub mod gcm_sel;
pub mod hkdf;
pub mod hmac;
pub mod hmac_fix;
mod mont;
pub mod p256;
pub mod rsa;
pub mod sha256;
pub mod siphash;
pub mod p256_group;
