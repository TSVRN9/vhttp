//! The shipped binary as an operator meets it: what it refuses and says, the socket it makes, and that it answers.
#[path = "common/serve.rs"]
mod serve;
use serve::{serve, serve_by};
use std::net::UdpSocket;
use std::process::Command;
use std::time::Duration;

const DATA: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/data/");
const LOADER: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/../loader/tests/data/");

/// The exit code and what is printed, for arguments the server refuses.
fn refused(args: &[&str]) -> (i32, String) {
    let o = Command::new(env!("CARGO_BIN_EXE_os")).args(args).output().unwrap();
    assert!(o.stdout.is_empty());
    (o.status.code().unwrap(), String::from_utf8(o.stderr).unwrap())
}

#[test]
fn refusals_name_their_reason() {
    let (cert, key) = (format!("{DATA}cert.pem"), format!("{DATA}key.pem"));
    let nosan = format!("{LOADER}rsa-nosan-cert.pem");
    let rsa = format!("{LOADER}rsa-key.pem");
    let taken = UdpSocket::bind("127.0.0.1:0").unwrap();
    let at = taken.local_addr().unwrap().to_string();
    let big = format!("{}/big.pem", env!("CARGO_TARGET_TMPDIR"));
    std::fs::write(&big, vec![b'-'; (1 << 20) + 1]).unwrap();
    for (args, says) in [
        (vec![], "server: usage: os --cert FILE --key FILE [ADDRESS]\n".to_string()),
        (vec!["--cert", &cert, "--key", &key, "localhost"], "server: ADDRESS is not A.B.C.D:PORT or [IPV6]:PORT\n".into()),
        (vec!["--cert", "/nonexistent", "--key", &key], "server: cannot read /nonexistent: errno 2\n".into()),
        (vec!["--cert", DATA, "--key", &key], format!("server: cannot read {DATA}: errno 21\n")),
        // a file without an end is read up to the bound, not for ever
        (vec!["--cert", "/dev/zero", "--key", &key], "server: cannot read /dev/zero: longer than 1 MiB\n".into()),
        (vec!["--cert", &big, "--key", &key], format!("server: cannot read {big}: longer than 1 MiB\n")),
        (
            vec!["--cert", &key, "--key", &key, "127.0.0.1:0"],
            "server: the certificate file is not PEM holding CERTIFICATE blocks and nothing else\n".into(),
        ),
        (
            vec!["--cert", &nosan, "--key", &rsa, "127.0.0.1:0"],
            "server: the server's certificate names no DNS name or IP address (subjectAltName)\n".into(),
        ),
        (vec!["--cert", &cert, "--key", &key, &at], "server: cannot bind the address: errno 98\n".into()),
    ] {
        assert_eq!(refused(&args), (1, says), "{args:?}");
    }
}

/// Sends a long header of an unknown version until the server answers: a Version Negotiation packet (RFC 9000 §17.2.1)
/// with our connection IDs back, from the address asked.
fn negotiates(from: &str, to: &str) {
    let s = UdpSocket::bind(from).unwrap();
    s.set_read_timeout(Some(Duration::from_millis(100))).unwrap();
    let mut d = vec![0xc0, 0x1a, 0x2a, 0x3a, 0x4a, 4, 1, 2, 3, 4, 3, 7, 8, 9];
    d.resize(1200, 0);
    let mut b = [0u8; 2048];
    for _ in 0..100 {
        s.send_to(&d, to).unwrap();
        if let Ok((n, a)) = s.recv_from(&mut b) {
            assert_eq!(a, to.parse().unwrap());
            assert_eq!(b[1..14], [0, 0, 0, 0, 3, 7, 8, 9, 4, 1, 2, 3, 4]);
            assert!(n > 14);
            return;
        }
    }
    panic!("no answer from {to}");
}

/// SIGTERM and SIGINT end an idle server with exit code 0; until then they kill nothing.
#[test]
fn stop_signals_end_the_server() {
    for sig in ["-TERM", "-INT"] {
        // a gate's background job ignores SIGINT, and what is ignored at the start stays ignored
        let env = || {
            let mut env = Command::new("env");
            env.args(["--default-signal=INT,TERM", env!("CARGO_BIN_EXE_os")]);
            env
        };
        let mut s = serve_by(env, "127.0.0.1");
        // it has answered, so the signals are blocked
        negotiates("127.0.0.1:0", &format!("127.0.0.1:{}", s.1));
        assert!(Command::new("kill").args([sig, &s.0.id().to_string()]).status().unwrap().success());
        let mut code = None;
        for _ in 0..200 {
            code = s.0.try_wait().unwrap();
            if code.is_some() {
                break;
            }
            std::thread::sleep(Duration::from_millis(10));
        }
        assert_eq!(code.and_then(|c| c.code()), Some(0), "{sig}");
    }
}

/// A SIGINT that was ignored when the server started, as in a shell's background job, stays ignored; SIGTERM ends it.
#[test]
fn an_ignored_signal_stays_ignored() {
    let sh = || {
        let mut sh = Command::new("sh");
        sh.args(["-c", "trap '' INT; exec \"$0\" \"$@\"", env!("CARGO_BIN_EXE_os")]);
        sh
    };
    let mut s = serve_by(sh, "127.0.0.1");
    let to = format!("127.0.0.1:{}", s.1);
    negotiates("127.0.0.1:0", &to);
    let kill = |sig: &str, id: u32| assert!(Command::new("kill").args([sig, &id.to_string()]).status().unwrap().success());
    kill("-INT", s.0.id());
    // the signal came before `kill` ended, and a server that stops answers one more datagram at most
    for _ in 0..3 {
        negotiates("127.0.0.1:0", &to);
    }
    assert!(s.0.try_wait().unwrap().is_none());
    kill("-TERM", s.0.id());
    assert_eq!(s.0.wait().unwrap().code(), Some(0));
}

#[test]
fn answers_ipv4_and_ipv6_peers() {
    let s = serve("127.0.0.1");
    negotiates("127.0.0.1:0", &format!("127.0.0.1:{}", s.1));
    if UdpSocket::bind("[::1]:0").is_err() {
        eprintln!("no IPv6 here: the dual-stack half is skipped");
        return;
    }
    let s = serve("[::]");
    negotiates("[::1]:0", &format!("[::1]:{}", s.1));
    negotiates("127.0.0.1:0", &format!("127.0.0.1:{}", s.1));
    negotiates("127.0.0.1:0", &format!("127.0.0.2:{}", s.1));
}

/// A server on every address answers from the one asked, not from the one its route would pick.
#[test]
fn answers_from_the_address_asked() {
    let s = serve("0.0.0.0");
    for ip in ["127.0.0.1", "127.0.0.2", "127.3.4.5"] {
        negotiates("127.0.0.1:0", &format!("{ip}:{}", s.1));
    }
}

/// No call a turn makes on the socket waits: the socket does not block, so a send the kernel has no room for is a lost
/// datagram (docs/rca/2026-12-28-a-send-that-waited.md).
#[test]
fn the_socket_does_not_block() {
    let s = serve("127.0.0.1");
    negotiates("127.0.0.1:0", &format!("127.0.0.1:{}", s.1));
    let dir = format!("/proc/{}", s.0.id());
    let mut sockets = 0;
    for e in std::fs::read_dir(format!("{dir}/fd")).unwrap() {
        let e = e.unwrap();
        let Ok(to) = std::fs::read_link(e.path()) else { continue };
        // standard input, output and error are the test's
        if e.file_name().to_str().unwrap().parse::<i32>().unwrap() < 3 || !to.to_str().unwrap().starts_with("socket:") {
            continue;
        }
        let info = std::fs::read_to_string(format!("{dir}/fdinfo/{}", e.file_name().to_str().unwrap())).unwrap();
        let flags = info.lines().find_map(|l| l.strip_prefix("flags:")).unwrap().trim();
        assert_ne!(u32::from_str_radix(flags, 8).unwrap() & 0o4000, 0, "O_NONBLOCK, flags {flags}");
        sockets += 1;
    }
    assert_eq!(sockets, 1);
}
