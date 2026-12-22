//! The plain-Rust adapter (design §5.2, §5.5): the syscalls, and no decision the verified shell could make. `OsIo`
//! implements `shell::io::Io` by forwarding each method to one std call; `start` reads the operator's arguments and
//! files, binds the socket with the DF request (the one `unsafe` item), and boots the verified `Server`, whose pub fns
//! have no requires. The `os` binary (src/main.rs) is `start` then `shell::run` over
//! `shell::units_g::qsg_needs::ShippedUnits`.
#![deny(unsafe_code)]

use core::ffi::{c_int, c_uint, c_void};
use shell::io::{Io, RAND_POOL};
use shell::server::Server;
use shell::theorem::{Addr, MAX_RECV};
use shell::units::Units;
use std::fs::File;
use std::io::Read;
use std::net::{Ipv6Addr, SocketAddr, UdpSocket};
use std::os::fd::AsRawFd;
use std::time::{Duration, Instant};

pub struct OsIo {
    sock: UdpSocket,
    start: Instant,
    urandom: File,
}

/// `Addr`'s bytes (theorem.rs): family (4 or 6), the address (IPv4 as v4-mapped IPv6), the port big-endian.
pub fn addr_of(a: SocketAddr) -> Addr {
    let (fam, ip) = match a {
        SocketAddr::V4(v) => (4u8, v.ip().to_ipv6_mapped()),
        SocketAddr::V6(v) => (6u8, *v.ip()),
    };
    let mut b = [0u8; 19];
    b[0] = fam;
    b[1..17].copy_from_slice(&ip.octets());
    b[17..19].copy_from_slice(&a.port().to_be_bytes());
    Addr { b }
}

pub fn socket_of(a: &Addr) -> SocketAddr {
    let port = u16::from_be_bytes([a.b[17], a.b[18]]);
    let mut ip = [0u8; 16];
    ip.copy_from_slice(&a.b[1..17]);
    let ip = Ipv6Addr::from(ip);
    match (a.b[0], ip.to_ipv4_mapped()) {
        (4, Some(v4)) => SocketAddr::from((v4, port)),
        _ => SocketAddr::from((ip, port)),
    }
}

#[cfg(not(target_os = "linux"))]
compile_error!("the socket options below are Linux's numbers");

extern "C" {
    /// setsockopt(2), from the libc.so.6 std links.
    fn setsockopt(fd: c_int, level: c_int, name: c_int, val: *const c_void, len: c_uint) -> c_int;
}

// <linux/in.h> and <linux/in6.h>: the kernel's ABI, the same on every Linux target.
const IPPROTO_IP: c_int = 0;
const IP_MTU_DISCOVER: c_int = 10;
const IP_PMTUDISC_PROBE: c_int = 3;
const IPPROTO_IPV6: c_int = 41;
const IPV6_MTU_DISCOVER: c_int = 23;
const IPV6_PMTUDISC_PROBE: c_int = 3;
const IPV6_DONTFRAG: c_int = 62;

/// Requests the DF bit (RFC 9000 §14; design §5.5 item 4), the adapter's one `unsafe` item: std has no API for it.
/// IPv4: `IP_PMTUDISC_PROBE`. IPv6: `IPV6_PMTUDISC_PROBE` and `IPV6_DONTFRAG`, and `IP_PMTUDISC_PROBE` too, which the
/// kernel applies to a dual-stack socket's v4-mapped peers (quinn-udp sets the same three). Every option is tried;
/// the result, `true` when all were set, is recorded in the history (`Ev::DfRequested`).
#[allow(unsafe_code)]
fn request_df(sock: &UdpSocket, ipv6: bool) -> bool {
    let fd = sock.as_raw_fd();
    let opt = |level: c_int, name: c_int, val: c_int| {
        let p = &val as *const c_int as *const c_void;
        // SAFETY: `fd` is the open socket `sock` owns; `p` points to a live `c_int` whose size is passed.
        unsafe { setsockopt(fd, level, name, p, std::mem::size_of::<c_int>() as c_uint) == 0 }
    };
    let v4 = opt(IPPROTO_IP, IP_MTU_DISCOVER, IP_PMTUDISC_PROBE);
    if ipv6 {
        opt(IPPROTO_IPV6, IPV6_MTU_DISCOVER, IPV6_PMTUDISC_PROBE)
            & opt(IPPROTO_IPV6, IPV6_DONTFRAG, 1)
            & v4
    } else {
        v4
    }
}

impl OsIo {
    /// A UDP socket on `addr` with the DF request made, and the request's result.
    pub fn bind(addr: SocketAddr) -> std::io::Result<(OsIo, bool)> {
        let sock = UdpSocket::bind(addr)?;
        let df = request_df(&sock, addr.is_ipv6());
        Ok((OsIo { sock, start: Instant::now(), urandom: File::open("/dev/urandom")? }, df))
    }
}

impl Io for OsIo {
    fn recv(&mut self, buf: &mut [u8; MAX_RECV], wait_until: Option<u64>) -> Option<(usize, Addr)> {
        // a zero timeout is an error for std, so the wait is at least 1 µs
        let limit = wait_until.map(|t| Duration::from_micros(t.saturating_sub(self.clock()).max(1)));
        self.sock.set_read_timeout(limit).ok()?;
        let (n, from) = self.sock.recv_from(buf).ok()?;
        Some((n, addr_of(from)))
    }

    fn send(&mut self, d: &[u8], to: Addr) -> bool {
        matches!(self.sock.send_to(d, socket_of(&to)), Ok(n) if n == d.len())
    }

    fn clock(&mut self) -> u64 {
        u64::try_from(self.start.elapsed().as_micros()).unwrap_or(u64::MAX)
    }

    fn random(&mut self, out: &mut [u8; RAND_POOL]) {
        // no fallback (today's `fill_random`): without fresh bytes the process stops
        if self.urandom.read_exact(out).is_err() {
            std::process::abort();
        }
    }

    fn log(&mut self, line: &[u8]) {
        use std::io::Write;
        let mut e = std::io::stderr().lock();
        let _ = e.write_all(line).and_then(|_| e.write_all(b"\n"));
    }
}

/// The operator's inputs, forwarded as bytes: every argument, and for each one the contents of the regular file it
/// names (empty when it names none). The verified loader decides what they mean (fills SH-6..8).
pub fn inputs() -> (Vec<Vec<u8>>, Vec<Vec<u8>>) {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    let files = args
        .iter()
        .map(|a| match std::fs::metadata(a) {
            Ok(m) if m.is_file() => std::fs::read(a).unwrap_or_default(),
            _ => vec![],
        })
        .collect();
    (args.into_iter().map(|a| a.into_encoded_bytes()).collect(), files)
}

/// The shipped server: `shell::units_g::UnitsG` over the route table, with connection `S` (UNITS-2).
pub type ShippedServer<'a, S> = Server<'a, shell::units_g::ShellUnits<'a, S>>;

/// Reads the inputs, binds the socket with the DF request, and boots the verified server with units `U`: what the
/// `os` binary runs before `shell::run`. `cfg` holds the loaded configuration the connections borrow.
pub fn start<'a, U: Units<'a>>(cfg: &'a mut Option<shell::server::ServerConfig>) -> Result<(Server<'a, U>, OsIo), String> {
    let (args, mut files) = inputs();
    // the verified loader's address (`loader::load::listen`); `boot` refuses the same arguments when this is None
    let addr = socket_of(&loader::load::listen(&args).0.ok_or("usage: --cert FILE --key FILE [ADDRESS]")?);
    let (mut io, df) = OsIo::bind(addr).map_err(|e| format!("bind {addr}: {e}"))?;
    let s = Server::<U>::boot(&args, &files, df, &mut io, cfg);
    // the key file's bytes are done with (tr-43)
    let _ = loader::load::forget_files(&mut files);
    let s = s.ok_or_else(|| "configuration refused".to_string())?;
    Ok((s, io))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn addr_round_trips() {
        for a in ["127.0.0.1:4433", "[::1]:443", "[2001:db8::7]:65535", "0.0.0.0:0"] {
            let s: SocketAddr = a.parse().unwrap();
            assert_eq!(socket_of(&addr_of(s)), s);
        }
        assert_eq!(addr_of("10.1.2.3:258".parse().unwrap()).b[0], 4);
        assert_eq!(addr_of("[::1]:1".parse().unwrap()).b[17..19], [0, 1]);
    }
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
