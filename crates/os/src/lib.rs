//! The plain-Rust adapter (design §5.2, §5.5): the syscalls, and no decision the verified shell could make. `OsIo`
//! implements `shell::io::Io`, over std (`std_io`, the default) or over `rt`'s system calls in the static executable without libc
//! (`raw_io`, feature `nostd`, docs/x86/runtime.md); `start` binds the socket with the DF request and boots the verified
//! `Server`, whose pub fns have no requires. The `os` binary (src/main.rs) is `start` then `shell::run` over
//! `shell::units_g::qsg_needs::ShippedUnits`.
#![deny(unsafe_code)]
#![cfg_attr(feature = "nostd", no_std)]
#[cfg(feature = "nostd")]
extern crate alloc;
#[cfg(feature = "nostd")]
use alloc::{string::{String, ToString}, vec::Vec};

#[cfg(feature = "nostd")]
mod raw_io;
#[cfg(feature = "nostd")]
pub use raw_io::*;
#[cfg(not(feature = "nostd"))]
mod std_io;
#[cfg(not(feature = "nostd"))]
pub use std_io::*;

use shell::server::Server;
use shell::units::Units;

/// The shipped server: `shell::units_g::UnitsG` over the route table, with connection `S` (UNITS-2).
pub type ShippedServer<'a, S> = Server<'a, shell::units_g::ShellUnits<'a, S>>;

/// Binds the socket with the DF request, and boots the verified server on the inputs (`inputs`) with units `U`: what the
/// `os` binary runs before `shell::run`. `cfg` holds the loaded configuration the connections borrow.
pub fn start<'a, U: Units<'a>>(inp: (Vec<Vec<u8>>, Vec<Vec<u8>>), cfg: &'a mut Option<shell::server::ServerConfig>) -> Result<(Server<'a, U>, OsIo), String> {
    let (args, files) = inp;
    // the verified loader's address (`loader::load::listen`); `boot` refuses the same arguments when this is None
    let addr = loader::load::listen(&args).0.ok_or("usage: --cert FILE --key FILE [ADDRESS]")?;
    let (mut io, df) = OsIo::open(&addr)?;
    let s = Server::<U>::boot(&args, &files, df, &mut io, cfg).ok_or_else(|| "configuration refused".to_string())?;
    Ok((s, io))
}

// Duvet exceptions the shell carried before the cutover (crates/server/src/lib.rs), kept with the adapter that binds the
// socket: the shipped binary sets no flow label and reads no ICMP, and the bind requests DF with PMTUDISC_PROBE.
//= https://www.rfc-editor.org/rfc/rfc9000#section-14
//= type=exception
//= reason=Every datagram is at most MAX_DATAGRAM, and a path that fails the 1200-byte probe gets only probes and CONNECTION_CLOSE (3d2's P17 gate, Paths::mtu_failed in conn.rs).
//# QUIC MUST NOT be used if the network path cannot support a
//# maximum datagram size of at least 1200 bytes.

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.7
//= type=exception
//= reason=The shell never sets a flow label; any label is the kernel's (the OS UDP stack; carryover sc-cf-shell-exceptions).
//# The flow label generation MUST be designed to minimize the chances of
//# linkability with a previously used flow label, as a stable flow label
//# would enable correlating activity on multiple paths; see Section 9.5.

//= https://www.rfc-editor.org/rfc/rfc9000#section-14.2.1
//= type=exception
//= reason=No ICMP is read (no IP_RECVERR), and PMTUDISC_PROBE makes the kernel ignore ICMP PMTU for our sends (carryover sc-cf-shell-exceptions).
//# An endpoint MUST ignore an ICMP message that claims the PMTU has
//# decreased below QUIC's smallest allowed maximum datagram size.

//= https://www.rfc-editor.org/rfc/rfc9000#section-14.2.1
//= type=exception
//= reason=No ICMP is read (no IP_RECVERR), and PMTUDISC_PROBE makes the kernel ignore ICMP PMTU for our sends (carryover sc-cf-shell-exceptions).
//# ICMP message validation MUST include matching IP addresses and UDP
//# ports [RFC8085] and, when possible, connection IDs to an active QUIC
//# session.

//= https://www.rfc-editor.org/rfc/rfc9000#section-14.2.1
//= type=exception
//= reason=No ICMP is read (no IP_RECVERR), and PMTUDISC_PROBE makes the kernel ignore ICMP PMTU for our sends (carryover sc-cf-shell-exceptions).
//# An endpoint MUST NOT increase the PMTU based on ICMP messages; see
//# Item 6 in Section 3 of [DPLPMTUD].
