//! The verified startup loader (design §5.2, §9.2; fills SH-6, SH-7, SH-8): from the operator's arguments and the
//! files they name to the server's certificate chains, keys and listen address. `config_of` is the loader's spec;
//! `load` equals it, with every reject an `Err` naming its reason.
//! - SH-6: `args` (the argument grammar), `addr` (the listen address), `pem` and `b64` (RFC 7468 and RFC 4648),
//!   `der` (X.690) and `pkcs8` (RFC 5208 with RFC 5915 and RFC 8017 keys);
//! - SH-7: `big` (the integer arithmetic), `pratt` (primality by a checked certificate) and `rsakey` (`rsa_key_wf`);
//! - SH-8: `x509` (RFC 5280: the fields the end-entity checks and `chain_schemes` read).
pub mod addr;
pub mod args;
pub mod b64;
pub mod big;
pub mod der;
pub mod pem;
pub mod pkcs8;
pub mod pratt;
pub mod rsakey;
pub mod x509;
