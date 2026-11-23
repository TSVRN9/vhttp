#![allow(unused_braces)]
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
pub mod hkdf;
pub mod hmac;
mod mont;
pub mod p256;
pub mod rsa;
pub mod sha256;
mod p256_group;
