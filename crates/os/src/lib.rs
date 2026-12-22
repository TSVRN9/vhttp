//! The plain-Rust adapter (design §5.2, §5.5): the syscalls, and no decision the verified shell could make. What each fn here
//! does is checked on its MIR against tools/ct-driver/expected-forward.txt (`ctmir::fwd`). `OsIo`
//! implements `shell::io::Io` by forwarding each method to one std call; `start` reads the operator's arguments and
//! files, binds the socket with the DF request (the one `unsafe` item), and boots the verified `Server`, whose pub fns
//! have no requires. The `os` binary (src/main.rs) is `start` then `shell::run` over
//! `shell::units_g::qsg_needs::ShippedUnits`.
#![deny(unsafe_code)]

use shell::io::{Io, RAND_POOL};
use shell::server::Server;
use shell::theorem::{Addr, MAX_RECV};
use shell::units::Units;
use std::ffi::OsString;
use std::fs::File;
use std::io::Read;
use std::net::{IpAddr, Ipv6Addr, SocketAddr, UdpSocket};
use std::os::fd::AsRawFd;
use std::path::Path;
use std::time::{Duration, Instant};

pub struct OsIo {
    sock: UdpSocket,
    start: Instant,
    urandom: File,
}

/// `Addr`'s bytes (theorem.rs): family (4 or 6), the address (IPv4 as v4-mapped IPv6), the port big-endian.
pub fn addr_of(a: SocketAddr) -> Addr {
    match a.ip() {
        IpAddr::V4(v) => addr_bytes(4, v.to_ipv6_mapped(), a.port()),
        IpAddr::V6(v) => addr_bytes(6, v, a.port()),
    }
}

fn addr_bytes(fam: u8, ip: Ipv6Addr, port: u16) -> Addr {
    let i = ip.octets();
    let p = port.to_be_bytes();
    Addr {
        b: [
            fam, i[0], i[1], i[2], i[3], i[4], i[5], i[6], i[7], i[8], i[9], i[10], i[11], i[12], i[13], i[14], i[15], p[0], p[1],
        ],
    }
}

pub fn socket_of(a: Addr) -> SocketAddr {
    let b = a.b;
    let port = u16::from_be_bytes([b[17], b[18]]);
    let ip = Ipv6Addr::from([
        b[1], b[2], b[3], b[4], b[5], b[6], b[7], b[8], b[9], b[10], b[11], b[12], b[13], b[14], b[15], b[16],
    ]);
    match (b[0], ip.to_ipv4_mapped()) {
        (4, Some(v4)) => SocketAddr::from((v4, port)),
        _ => SocketAddr::from((ip, port)),
    }
}

/// Requests the DF bit (RFC 9000 §14; design §5.5 item 4), the adapter's one `unsafe` item: std has no API for it.
/// IPv4: `IP_PMTUDISC_PROBE`. IPv6: `IPV6_PMTUDISC_PROBE` and `IPV6_DONTFRAG`, and `IP_PMTUDISC_PROBE` too, which the
/// kernel applies to a dual-stack socket's v4-mapped peers (quinn-udp sets the same three). Every option is tried;
/// the result, `true` when all were set, is recorded in the history (`Ev::DfRequested`); `Server::boot` refuses `false`.
fn request_df(sock: &UdpSocket, ipv6: bool) -> bool {
    let v4 = set_opt(sock, libc::IPPROTO_IP, libc::IP_MTU_DISCOVER, libc::IP_PMTUDISC_PROBE);
    if ipv6 {
        set_opt(sock, libc::IPPROTO_IPV6, libc::IPV6_MTU_DISCOVER, libc::IPV6_PMTUDISC_PROBE)
            & set_opt(sock, libc::IPPROTO_IPV6, libc::IPV6_DONTFRAG, 1)
            & v4
    } else {
        v4
    }
}

const C_INT_LEN: libc::socklen_t = std::mem::size_of::<libc::c_int>() as libc::socklen_t;

/// One `setsockopt` of a `c_int`; whether it was set.
#[allow(unsafe_code)]
fn set_opt(sock: &UdpSocket, level: libc::c_int, name: libc::c_int, val: libc::c_int) -> bool {
    let p = &val as *const libc::c_int as *const libc::c_void;
    // SAFETY: the descriptor is the open socket `sock` owns; `p` points to a live `c_int` whose size is passed.
    unsafe { libc::setsockopt(sock.as_raw_fd(), level, name, p, C_INT_LEN) == 0 }
}

impl OsIo {
    /// A UDP socket on `addr` with the DF request made, and the request's result.
    pub fn bind(addr: SocketAddr) -> std::io::Result<(OsIo, bool)> {
        let sock = match UdpSocket::bind(addr) {
            Ok(s) => s,
            Err(e) => return Err(e),
        };
        let df = request_df(&sock, addr.is_ipv6());
        let start = Instant::now();
        match File::open("/dev/urandom") {
            Ok(urandom) => Ok((OsIo { sock, start, urandom }, df)),
            Err(e) => Err(e),
        }
    }
}

impl Io for OsIo {
    fn recv(&mut self, buf: &mut [u8; MAX_RECV], wait_until: Option<u64>) -> Option<(usize, Addr)> {
        // a zero timeout is an error for std, so the wait is at least 1 µs
        let limit = match wait_until {
            Some(t) => Some(Duration::from_micros(t.saturating_sub(self.clock()).max(1))),
            // not the literal `None`: rustc folds it to a constant with unset bytes, which the forwarder check does not read
            None => Option::default(),
        };
        match self.sock.set_read_timeout(limit) {
            Ok(()) => match self.sock.recv_from(buf) {
                Ok((n, from)) => Some((n, addr_of(from))),
                Err(_) => None,
            },
            Err(_) => None,
        }
    }

    fn send(&mut self, d: &[u8], to: Addr) -> bool {
        match self.sock.send_to(d, socket_of(to)) {
            Ok(n) => n == d.len(),
            Err(_) => false,
        }
    }

    fn clock(&mut self) -> u64 {
        u64::try_from(self.start.elapsed().as_micros()).unwrap_or(u64::MAX)
    }

    fn random(&mut self, out: &mut [u8; RAND_POOL]) {
        // no fallback (today's `fill_random`): without fresh bytes the process stops
        // one read, with no loop to pay for: the device cuts a read short only for a signal handler, and we install none
        if self.urandom.read(out).ok() != Some(RAND_POOL) {
            std::process::abort();
        }
    }

    fn log(&mut self, line: &[u8]) {
        use std::io::Write;
        let mut e = std::io::stderr().lock();
        if let Ok(()) = e.write_all(line) {
            let _ = e.write_all(b"\n");
        }
    }
}

/// The operator's inputs, forwarded as bytes: every argument, and for each one the contents of the regular file it
/// names (empty when it names none). The verified loader decides what they mean (fills SH-6..8).
pub fn inputs() -> (Vec<Vec<u8>>, Vec<Vec<u8>>) {
    let args: Vec<OsString> = std::env::args_os().skip(1).collect();
    let files = args.iter().map(contents).collect();
    (args.into_iter().map(OsString::into_encoded_bytes).collect(), files)
}

fn contents(a: &OsString) -> Vec<u8> {
    let path: &Path = a.as_ref();
    if path.is_file() {
        std::fs::read(a).unwrap_or_default()
    } else {
        vec![]
    }
}

/// The shipped server: `shell::units_g::UnitsG` over the route table, with connection `S` (UNITS-2).
pub type ShippedServer<'a, S> = Server<'a, shell::units_g::ShellUnits<'a, S>>;

/// Reads the inputs, binds the socket with the DF request, and boots the verified server with units `U`: what the
/// `os` binary runs before `shell::run`. `cfg` holds the loaded configuration the connections borrow.
pub fn start<'a, U: Units<'a>>(cfg: &'a mut Option<shell::server::ServerConfig>) -> Result<(Server<'a, U>, OsIo), String> {
    let (args, mut files) = inputs();
    // the verified loader's address (`loader::load::listen`); `boot` refuses the same arguments when this is None
    let addr = match loader::load::listen(&args).0 {
        Some(a) => socket_of(a),
        None => return Err(String::from("usage: --cert FILE --key FILE [ADDRESS]")),
    };
    let (mut io, df) = match OsIo::bind(addr) {
        Ok(r) => r,
        Err(e) => return Err(format!("bind {addr}: {e}")),
    };
    let s = Server::<U>::boot(&args, &files, df, &mut io, cfg);
    // the key file's bytes are done with (tr-43)
    let _ = loader::load::forget_files(&mut files);
    match s {
        Some(s) => Ok((s, io)),
        None if df => Err(String::from("configuration refused")),
        None => Err(String::from("the kernel refused the DF bit (RFC 9000 section 14)")),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn addr_round_trips() {
        for a in ["127.0.0.1:4433", "[::1]:443", "[2001:db8::7]:65535", "0.0.0.0:0"] {
            let s: SocketAddr = a.parse().unwrap();
            assert_eq!(socket_of(addr_of(s)), s);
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
