//! The server's process over the system calls: `start` reads the operator's files
//! and makes the socket, `Host` is the `Io` the turns use, and `program` is the whole process, whose result is the exit
//! code. Everything here is verified; `crates/os` holds the calls and `main`.
use byteq::wipe::*;
use vstd::prelude::*;

use crate::io::{Io, RAND_POOL, X_RANDOM};
use crate::server::{Server, ServerConfig};
#[cfg(verus_keep_ghost)]  // spec fn: erased in a plain build
use crate::server::x_boot;
use crate::sockaddr::*;
use crate::sys::*;
use crate::theorem::{Addr, MAX_RECV};
use crate::turns::Turns;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::turns::{asked, lemma_asked_more};
#[cfg(verus_keep_ghost)]
use crate::wire::*;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::theorem::{server_ok, server_ok_run, Ev, SpecConfig, SpecServer, Unit};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::compose::explained;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::fair::{asks_of, backlog_served, lemma_run_in, placed, run_at, run_in, sched_real, socket_asked, woven, Run};
#[cfg(verus_keep_ghost)]  // spec and proof fns: erased in a plain build
use crate::taken::{datagrams_ok, lemma_datagrams};
use crate::units_g::qsg_needs::ShippedUnits;
use byteq::budget::{mint, tick, Budget};
use loader::load::args::args_x;
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use loader::load::args::{lemma_args_in, spec_args};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use loader::load::{allowed_load_err, config_of, lemma_tot_ge, spec_listen, tot};
use loader::load::{listen, LoadErr};

verus! {

/// The most bytes of one of the operator's files. The certificate entries hold at most 64 KiB (`tls::config`'s
/// MAX_CERT_CHAIN) and PEM adds a third, so no chain or key the loader accepts comes near it.
pub const MAX_FILE: usize = 0x10_0000;

/// Why the process ends before it serves: each names the call or the file, and `LoadErr` the clause.
pub enum Refusal {
    Load(LoadErr),
    /// The file argument `i` names cannot be opened or read (the call's result), or is longer than `MAX_FILE` (`None`).
    File { i: usize, r: Option<i64> },
    Socket(i64),
    /// The DF bit cannot be asked for (RFC 9000 §14), or an IPv6 socket cannot take IPv4 peers.
    Option(i64),
    Bind(i64),
    /// SIGTERM and SIGINT cannot be turned into a descriptor.
    Signals(i64),
}

pub type Strs = Seq<Seq<u8>>;

pub open spec fn strs(v: Seq<Vec<u8>>) -> Strs {
    v.map_values(|x: Vec<u8>| x@)
}

// =====================================================================================================================
// What start-up did, over the calls made
// =====================================================================================================================

/// The bytes of `c`, in order.
pub open spec fn joined(c: Strs) -> Seq<u8>
    decreases c.len(),
{
    if c.len() == 0 {
        Seq::empty()
    } else {
        joined(c.drop_last()) + c.last()
    }
}

/// The calls that read a whole file: open, reads that got `c`, one that got nothing, close.
pub open spec fn file_calls(path: Seq<u8>, fd: i32, c: Strs) -> Seq<Call> {
    seq![Call::Open { path, fd: fd as i64 }]  // rfc-quantity: seq!: POSIX.1 open: the open, the first call made for a file
        + c.map_values(|b: Seq<u8>| Call::Read { fd, got: b }) + seq![  // rfc-quantity: seq!: POSIX.1 read: the read that got nothing, the end of the file, then the close
        Call::Read { fd, got: Seq::empty() },
        Call::Close { fd },
    ]
}

/// The options set on the socket, all of them, in order, each accepted: DF, and the server's own address of each datagram. IPv4 peers of an IPv6 socket get their DF bit
/// from the IPv4 option, so an IPv6 socket has both.
pub open spec fn option_calls(fd: i32, v4: bool) -> Seq<Call> {
    let v4_df = Call::SetOpt { fd, level: IPPROTO_IP, name: IP_MTU_DISCOVER, val: PMTUDISC_PROBE, r: 0 };
    if v4 {
        seq![v4_df, Call::SetOpt { fd, level: IPPROTO_IP, name: IP_PKTINFO, val: 1, r: 0 }]  // rfc-quantity: seq!: POSIX.1 setsockopt: the calls on an AF_INET socket, in order
    } else {
        seq![  // rfc-quantity: seq!: POSIX.1 setsockopt: the calls on an AF_INET6 socket, in order
            v4_df,
            Call::SetOpt { fd, level: IPPROTO_IPV6, name: IPV6_V6ONLY, val: 0, r: 0 },
            Call::SetOpt { fd, level: IPPROTO_IPV6, name: IPV6_MTU_DISCOVER, val: PMTUDISC_PROBE, r: 0 },
            Call::SetOpt { fd, level: IPPROTO_IPV6, name: IPV6_DONTFRAG, val: 1, r: 0 },
            Call::SetOpt { fd, level: IPPROTO_IPV6, name: IPV6_RECVPKTINFO, val: 1, r: 0 },
        ]
    }
}

/// The calls that make the socket for `a`: made, its options set, bound.
pub open spec fn socket_calls(fd: i32, a: loader::Addr) -> Seq<Call> {
    let v4 = a.b@[0] == 4;
    seq![Call::Socket { domain: if v4 { AF_INET } else { AF_INET6 }, fd: fd as i64 }]  // rfc-quantity: seq!: POSIX.1 socket: the call that makes the socket, before its options
        + option_calls(fd, v4) + seq![  // rfc-quantity: seq!: POSIX.1 bind: the bind, after the options
        Call::Bind { fd, sa: sockaddr_bytes(a.b@, no_link()), r: 0 },
    ]
}

/// The signals that ask the server to stop, as the kernel's set: SIGINT and SIGTERM, but for one that was ignored when the
/// process started (`acts`: what each does), as a shell without job control has SIGINT ignored in a background job.
pub open spec fn stop_mask(acts: (u64, u64)) -> u64 {
    match (acts.0 == SIG_IGN, acts.1 == SIG_IGN) {
        (false, false) => 0x4002,
        (true, false) => 0x4000,
        (false, true) => 0x2,
        (true, true) => 0,
    }
}

/// The calls that make SIGTERM and SIGINT readable instead of deadly: what each does is asked, then those not ignored are
/// blocked, then a descriptor made for them. No handler runs beside the server's code.
pub open spec fn signal_calls(fd: i32, acts: (u64, u64)) -> Seq<Call> {
    seq![  // rfc-quantity: seq!: POSIX.1 sigaction: the two sigaction calls, then sigprocmask and signalfd
        Call::SigAction { sig: SIGINT, r: (0, acts.0) },
        Call::SigAction { sig: SIGTERM, r: (0, acts.1) },
        Call::SigBlock { mask: stop_mask(acts), r: 0 },
        Call::SignalFd { mask: stop_mask(acts), fd: fd as i64 },
    ]
}

/// The files as the loader takes them: one for each argument, empty but for the two the arguments name.
pub open spec fn files_ok(argv: Strs, files: Strs, cert: Strs, key: Strs) -> bool {
    &&& files.len() == argv.len()
    &&& spec_args(argv) matches Some(a) && forall|i: int| 0 <= i < files.len() ==> #[trigger] files[i] == if i == a.cert {
        joined(cert)
    } else if i == a.key {
        joined(key)
    } else {
        Seq::empty()
    }
}

/// **What a start-up that serves did**: the certificate file read whole, then the key file, then the socket at the
/// address the arguments name, then the stop signals, and no other call. So the two files are all it opens, the DF bit is asked for on every
/// path (RFC 9000 §14), and no option asks the kernel for ICMP errors.
pub open spec fn started(argv: Strs, files: Strs, sock: i32, sig: i32, calls: Seq<Call>) -> bool {
    exists|cfd: i32, cert: Strs, kfd: i32, key: Strs, acts: (u64, u64)| #[trigger]
        started_by(argv, files, sock, sig, calls, cfd, cert, kfd, key, acts)
}

pub open spec fn started_by(
    argv: Strs,
    files: Strs,
    sock: i32,
    sig: i32,
    calls: Seq<Call>,
    cfd: i32,
    cert: Strs,
    kfd: i32,
    key: Strs,
    acts: (u64, u64),
) -> bool {
    &&& files_ok(argv, files, cert, key)
    &&& spec_args(argv) matches Some(a) && spec_listen(argv, a) matches Some(at) && calls == file_calls(argv[a.cert], cfd, cert)
        + file_calls(argv[a.key], kfd, key) + socket_calls(sock, at) + signal_calls(sig, acts)
}

/// The calls a turn's `Io` makes, on the socket and the log alone: none opens, configures or binds anything.
pub open spec fn turn_call(c: Call, sock: i32) -> bool {
    match c {
        Call::Wait { fd, .. } => fd == sock,
        Call::Recv { fd, .. } => fd == sock,
        Call::RecvErr { fd, .. } => fd == sock,
        Call::Send { fd, .. } => fd == sock,
        Call::Clock { .. } => true,
        Call::Random { .. } => true,
        Call::RandomErr { .. } => true,
        Call::Write { fd, .. } => fd == 2,
        _ => false,
    }
}

/// `b` is `a` and then calls of turns only.
pub open spec fn turned(a: Seq<Call>, b: Seq<Call>, sock: i32) -> bool {
    &&& a.len() <= b.len()
    &&& forall|i: int| 0 <= i < a.len() ==> #[trigger] b[i] == a[i]
    &&& forall|i: int| a.len() <= i < b.len() ==> turn_call(#[trigger] b[i], sock)
}

pub proof fn lemma_turned_push(a: Seq<Call>, b: Seq<Call>, sock: i32, c: Call)
    requires
        turned(a, b, sock),
        turn_call(c, sock),
    ensures
        turned(a, b.push(c), sock),
{
}

pub proof fn lemma_turned_refl(a: Seq<Call>, sock: i32)
    ensures
        turned(a, a, sock),
{
}

/// What a process that serves began with: its arguments, the bytes of the files they name, the calls start-up made
/// after it had the arguments, and whether the loader has taken the configuration.
pub ghost struct Began {
    pub argv: Strs,
    pub files: Strs,
    pub calls: Seq<Call>,
    pub loaded: bool,
}

impl Began {
    /// Every call up to the end of start-up.
    pub open spec fn log(self) -> Seq<Call> {
        seq![Call::Args(self.argv)] + self.calls
    }

    /// Start-up did what `started` says, on `sock` and `sig`, and what was loaded is a configuration.
    pub open spec fn ok(self, sock: i32, sig: i32) -> bool {
        &&& started(self.argv, self.files, sock, sig, self.calls)
        &&& self.loaded ==> config_of(self.argv, self.files) is Some
    }
}

/// **The whole life of a process that served** (`program`'s exit code 0), over every system call `l` it made: it read its
/// arguments, read the two files they name and made the socket (`started`), the loader took those bytes as a
/// configuration (`config_of`), and every later call is a turn's (`turn_call`): it opens, configures and binds nothing. It
/// ended because a stop signal came (`asked`). While it runs, `run`'s loop holds the rest at the end of every turn.
/// The datagrams `recvmsg` gave and `sendmsg` took, the times `clock_gettime` read and the bytes `getrandom` drew are
/// (`seen_by`), each in order, those of a history the server theorem holds of (`server_ok`, for a server with that
/// configuration's certificates); at most one datagram, the last, came too late to be in it. Every one in it was taken up by
/// the connection it names or has a stated reason that it was not, and every one sent has its cause (`datagrams_ok`).
pub open spec fn served(l: Seq<Call>) -> bool {
    exists|b: Began, sock: i32, sig: i32, h: Seq<Ev>, cfg: SpecConfig, w: Seq<Came>| #[trigger]
        served_by(l, b, sock, sig, h, cfg, w)
}

pub open spec fn served_by(l: Seq<Call>, b: Began, sock: i32, sig: i32, h: Seq<Ev>, cfg: SpecConfig, w: Seq<Came>) -> bool {
    &&& b.ok(sock, sig) && b.loaded
    &&& turned(b.log(), l, sock) && asked(l, sig)
    &&& config_of(b.argv, b.files) matches Some(c) && cfg.chains == c.chains
    &&& server_ok(h, cfg) && datagrams_ok(h, cfg)
    &&& tallies(seen_by(l), h, w) && w.len() <= 1
    &&& turns_fair(l, h, cfg)
}

/// Clause E6 over the calls `l` of a server with history `h`: a run `server_ok` holds of, and its turns since boot
/// (`fair::run_fair`), which go from view to view of that run (`woven`), each a stretch of `h` (`run_in`). Every wait of `l` is
/// that of the turn it was made in (`asks_of`, `placed`): one that could block, only with an empty backlog, no
/// request owed an answer (clause E2) and no timer due; none past a connection's timer (`fair::sleep_ok`). A turn with a timer due moves a due one past its clock, but for a turn
/// that drew no fresh connection IDs, sent `MAX_POLLS` datagrams or read the clock's last value (`wake::woke_ok`). Among the
/// turns with none due, a connection waits in the backlog no longer than its place there says (`backlog_served`, but for a turn
/// that drew no fresh connection IDs), and of any two one takes a datagram or asks the socket and gets none (`socket_asked`).
/// Open: turns with a timer due are not counted, so a timer due on every turn puts both off for ever. A turn's label is tied
/// to the views it goes between, not to each of the run's units between them, so units with no event can be read in or out.
/// That no wait is made with a datagram held is `Server::turn`'s ensures alone.
pub open spec fn turns_fair(l: Seq<Call>, h: Seq<Ev>, cfg: SpecConfig) -> bool {
    exists|r: Run, next: bool, run: Seq<SpecServer>, units: Seq<Unit>| #[trigger]
        turns_of(r, next, run, units, l, h, cfg)
}

pub open spec fn turns_of(r: Run, next: bool, run: Seq<SpecServer>, units: Seq<Unit>, l: Seq<Call>, h: Seq<Ev>, cfg: SpecConfig) -> bool {
    &&& server_ok_run(h, cfg, run, units) && run.len() > 0
    &&& run_at(r, run.last(), next) && woven(r, run) && run_in(r, h)
    &&& asks_of(r.ts) == asks(l) && placed(r)
    &&& backlog_served(r) && socket_asked(r)
}

/// `turns_fair` of a server whose `carried` holds.
proof fn lemma_turns_fair(l: Seq<Call>, r: Run, v: SpecServer, next: bool)
    requires
        run_at(r, v, next),
        sched_real(r, v),
        placed(r),
        asks_of(r.ts) == asks(l),
        backlog_served(r),
        socket_asked(r),
    ensures
        turns_fair(l, v.hist, v.cfg),
{
    lemma_run_in(r, v, next);
    reveal(sched_real);
    reveal(explained);
    let (run, units) = choose|run: Seq<SpecServer>, units: Seq<Unit>| #[trigger] explained(v, run, units) && woven(r, run);
    assert(turns_of(r, next, run, units, l, v.hist, v.cfg));
}

/// Start-up moves no datagram, reads no clock and draws nothing.
proof fn lemma_begun_quiet(b: Began, sock: i32, sig: i32)
    requires
        b.ok(sock, sig),
    ensures
        seen_by(b.log()) == Seen::none(),
{
    let l = b.log();
    assert forall|i: int| 0 <= i < l.len() implies #[trigger] still(l[i]) by {
        if i > 0 {
            assert(l[i] == b.calls[i - 1]);
        }
    }
    lemma_no_wire(l);
}

/// **The whole life of a process that did not serve** (exit code 1): it made start-up's calls up to the one that failed
/// (`allowed_start_err`), or all of them and drew its random bytes before the loader refused the files
/// (`allowed_load_err`); then it wrote one line to the operator, its last call. Left out, since no code runs after it to
/// state it: a process whose getrandom failed, at start-up or while it served, writes a line and ends there with exit
/// code 1 too (`Host::random`, by `Turns::stop_failed`).
pub open spec fn not_served(l: Seq<Call>) -> bool {
    &&& l.len() > 1
    &&& l.last() is Write && l.last()->Write_fd == 2
    &&& {
        ||| exists|argv: Strs, e: Refusal|
            l[0] == Call::Args(argv) && #[trigger] allowed_start_err(argv, l.subrange(1, l.len() - 1), e)
        ||| exists|b: Began, sock: i32, sig: i32, e: LoadErr| #[trigger]
            b.ok(sock, sig) && turned(b.log(), l, sock) && #[trigger] allowed_load_err(b.argv, b.files, e)
    }
}

// =====================================================================================================================
// Why start-up stops, over the calls made
// =====================================================================================================================

/// `path` was not read, and `calls` say why: it did not open (`Some`, the result of open), a read failed (`Some`, that
/// read's result), or the reads got more than `MAX_FILE` bytes (`None`).
/// POSIX.1 open: a file is read by open, read and close; the result of the one that failed is the reason.
pub open spec fn allowed_file_err(path: Seq<u8>, calls: Seq<Call>, r: Option<i64>) -> bool {
    match r {
        Some(e) => calls == seq![Call::Open { path, fd: e }] && !(0 <= e <= i32::MAX) || exists|fd: i32, c: Strs|  // rfc-quantity: seq!: POSIX.1 open: the one call made, an open that failed
            !(0 <= e <= CHUNK) && calls == #[trigger] cut_calls(path, fd, c).push(Call::ReadErr { fd, r: e }).push(
                Call::Close { fd },
            ),
        None => exists|fd: i32, c: Strs|
            joined(c).len() > MAX_FILE && calls == #[trigger] cut_calls(path, fd, c).push(Call::Close { fd }),
    }
}

/// `path` opened and `c` read from it.
pub open spec fn cut_calls(path: Seq<u8>, fd: i32, c: Strs) -> Seq<Call> {
    seq![Call::Open { path, fd: fd as i64 }] + c.map_values(|b: Seq<u8>| Call::Read { fd, got: b })  // rfc-quantity: seq!: POSIX.1 open: the open, before the reads
}

/// The socket was not made: `e` is the call that failed, with its result, and `last` that call.
/// POSIX.1 socket: the result of the socket, setsockopt or bind that failed is the reason.
pub open spec fn allowed_socket_err(last: Call, e: Refusal) -> bool {
    match e {
        Refusal::Socket(r) => !(0 <= r <= i32::MAX) && (last matches Call::Socket { fd, .. } && fd == r),
        Refusal::Option(r) => r != 0 && (last matches Call::SetOpt { r: got, .. } && got == r),
        Refusal::Bind(r) => r != 0 && (last matches Call::Bind { r: got, .. } && got == r),
        _ => false,
    }
}

/// The stop signals were not made readable: `e` is the call that failed, and `last` that call.
/// POSIX.1 sigaction: the result of the sigaction, sigprocmask or signalfd that failed is the reason.
pub open spec fn allowed_signal_err(last: Call, e: Refusal) -> bool {
    e matches Refusal::Signals(r) && match last {
        Call::SigAction { r: got, .. } => got.0 == r && r != 0,
        Call::SigBlock { r: got, .. } => got == r && r != 0,
        Call::SignalFd { fd, .. } => fd == r && !(0 <= r <= i32::MAX),
        _ => false,
    }
}

/// Start-up refused for `e`: the arguments miss their grammar, one of the two files was not read, or the socket was not
/// made; `calls` are the calls it made.
/// POSIX.1 open: the call that failed is the reason, or arguments that give no file to open or address to bind.
pub open spec fn allowed_start_err(argv: Strs, calls: Seq<Call>, e: Refusal) -> bool {
    match e {
        Refusal::Load(LoadErr::Usage) => spec_args(argv) is None,
        Refusal::Load(LoadErr::Address) => spec_args(argv) matches Some(a) && spec_listen(argv, a) is None,
        Refusal::Load(_) => false,
        Refusal::File { i, r } => spec_args(argv) matches Some(a) && {
            ||| i == a.cert && allowed_file_err(argv[a.cert], calls, r)
            ||| i == a.key && exists|fd: i32, c: Strs| #[trigger]
                after_file(argv[a.cert], fd, c, calls) && allowed_file_err(
                    argv[a.key],
                    calls.skip(file_calls(argv[a.cert], fd, c).len() as int),
                    r,
                )
        },
        _ => exists|cfd: i32, cert: Strs, kfd: i32, key: Strs, fd: i32, acts: (u64, u64)| #[trigger]
            unmade(argv, calls, e, cfd, cert, kfd, key, fd, acts),
    }
}

/// `calls` begin with `path` read whole.
pub open spec fn after_file(path: Seq<u8>, fd: i32, c: Strs, calls: Seq<Call>) -> bool {
    let f = file_calls(path, fd, c);
    f.len() <= calls.len() && calls.take(f.len() as int) == f
}

/// `calls` are `whole` up to a call that came out otherwise, the last one made.
pub open spec fn cut_short(calls: Seq<Call>, whole: Seq<Call>) -> bool {
    0 < calls.len() <= whole.len() && calls.drop_last() == whole.take(calls.len() - 1)
}

/// Both files were read whole, then the socket's calls (`socket_calls`) or, after them, the signals' (`signal_calls`)
/// were cut short by the call `e` names; nothing else was called.
pub open spec fn unmade(
    argv: Strs,
    calls: Seq<Call>,
    e: Refusal,
    cfd: i32,
    cert: Strs,
    kfd: i32,
    key: Strs,
    fd: i32,
    acts: (u64, u64),
) -> bool {
    spec_args(argv) matches Some(a) && spec_listen(argv, a) matches Some(at) && {
        let f = file_calls(argv[a.cert], cfd, cert) + file_calls(argv[a.key], kfd, key);
        let s = f + socket_calls(fd, at);
        ||| calls.len() > f.len() && calls.take(f.len() as int) == f && cut_short(calls.skip(f.len() as int), socket_calls(fd, at))
            && allowed_socket_err(calls.last(), e)
        ||| calls.len() > s.len() && calls.take(s.len() as int) == s && cut_short(calls.skip(s.len() as int), signal_calls(0, acts))
            && allowed_signal_err(calls.last(), e)
    }
}

/// A file that was read to its end is no refusal, whatever is claimed of it.
pub proof fn lemma_allowed_file_err_rejects(path: Seq<u8>, r: Option<i64>)
    ensures
        !allowed_file_err(path, file_calls(path, 3, Seq::empty()), r),
{
    let calls = file_calls(path, 3, Seq::empty());
    assert(calls =~= seq![Call::Open { path, fd: 3 }, Call::Read { fd: 3, got: Seq::empty() }, Call::Close { fd: 3 }]);
    match r {
        Some(e) => {
            assert forall|fd: i32, c: Strs| calls != #[trigger] cut_calls(path, fd, c).push(Call::ReadErr { fd, r: e }).push(
                Call::Close { fd },
            ) by {
                let w = cut_calls(path, fd, c).push(Call::ReadErr { fd, r: e }).push(Call::Close { fd });
                assert(w[w.len() - 2] == Call::ReadErr { fd, r: e });
                assert(calls[calls.len() - 2] == Call::Read { fd: 3, got: Seq::empty() });
            }
        },
        None => {
            assert forall|fd: i32, c: Strs| calls == #[trigger] cut_calls(path, fd, c).push(Call::Close { fd }) implies joined(c).len()
                == 0 by {
                let w = cut_calls(path, fd, c).push(Call::Close { fd });
                assert(w.len() == c.len() + 2);
                assert(w[1] == Call::Read { fd, got: c[0] });
                assert(calls[1] == Call::Read { fd: 3, got: Seq::empty() });
                assert(c.drop_last().len() == 0);
                reveal_with_fuel(joined, 2);
            }
        },
    }
}

/// A bind that succeeded is no refusal.
pub proof fn lemma_allowed_socket_err_rejects(fd: i32, sa: Seq<u8>, e: Refusal)
    ensures
        !allowed_socket_err(Call::Bind { fd, sa, r: 0 }, e),
{
}

/// A set that was blocked is no refusal.
pub proof fn lemma_allowed_signal_err_rejects(mask: u64, e: Refusal)
    ensures
        !allowed_signal_err(Call::SigBlock { mask, r: 0 }, e),
{
}

/// Arguments the grammar takes are not refused for their grammar, and no clause of the loader's is start-up's.
pub proof fn lemma_allowed_start_err_rejects(argv: Strs, calls: Seq<Call>)
    ensures
        spec_args(argv) is Some ==> !allowed_start_err(argv, calls, Refusal::Load(LoadErr::Usage)),
        !allowed_start_err(argv, calls, Refusal::Load(LoadErr::KeyRange)),
{
}

// =====================================================================================================================
// Start-up
// =====================================================================================================================

/// `read_file`'s ticks for a file of `n` bytes, less its path: a unit a byte, one a read that got some, one for the last, one
/// for the open, and the wipe.
pub open spec fn c_read_file(n: nat) -> nat {
    2 * n + 2 + CHUNK as nat
}

/// `start`'s ticks: the arguments read for the files' names and once more by `listen`, a slot an argument, two files and
/// their paths.
pub open spec fn x_start(argv: Strs) -> nat {
    25 * argv.len() + 8 * tot(argv) + 4 + 2 * c_read_file(MAX_FILE as nat)
}

/// The whole file at `path`: exactly the bytes the reads returned up to the one that returned none.
fn read_file<S: Sys>(h: &mut Rec<S>, path: &Vec<u8>, Tracked(b): Tracked<&mut Budget>) -> (r: (
    Result<Vec<u8>, Option<i64>>,
    Ghost<(i32, Strs)>,
))
    requires
        old(b).n() >= path@.len() + c_read_file(MAX_FILE as nat),
    ensures
        0 <= old(b).n() - final(b).n() <= path@.len() + c_read_file(MAX_FILE as nat),
        r.0 matches Ok(f) ==> old(b).n() - final(b).n() <= path@.len() + c_read_file(f@.len()),
        r.0 matches Ok(b) ==> b@ == joined(r.1@.1) && final(h).log() == old(h).log() + file_calls(path@, r.1@.0, r.1@.1),
        r.0 matches Err(e) ==> old(h).log().len() <= final(h).log().len() && final(h).log().take(old(h).log().len() as int)
            == old(h).log() && allowed_file_err(path@, final(h).log().skip(old(h).log().len() as int), e),
{
    let ghost l0 = h.log();
    let r = h.open_file(path, Tracked(b));
    let ghost b0 = b.n();
    if r < 0 || r > i32::MAX as i64 {
        proof {
            assert(h.log().take(l0.len() as int) =~= l0);
            assert(h.log().skip(l0.len() as int) =~= seq![Call::Open { path: path@, fd: r }]);
        }
        return (Err(Some(r)), Ghost((0i32, Seq::empty())));
    }
    let fd = r as i32;
    // at its full length from the start: no growing buffer leaves a copy of the key behind
    let mut out: Vec<u8> = Vec::with_capacity(MAX_FILE);
    let mut buf = [0u8; CHUNK];
    // the wipe of `buf`, a unit a byte
    tick(Tracked(b), CHUNK as u64);
    let ghost b1 = b.n();
    let ghost mut c: Strs = Seq::empty();
    let ghost first = seq![Call::Open { path: path@, fd: r }];
    assert(h.log() =~= l0 + first + c.map_values(|b: Seq<u8>| Call::Read { fd, got: b }));
    loop
        invariant
            b1 >= 2 * MAX_FILE + 1,
            0 <= b1 - b.n() <= 2 * out@.len(),
            b0 == b1 + CHUNK,
            old(b).n() == b0 + path@.len() + 1,
            out@.len() <= MAX_FILE,
            out@ == joined(c),
            l0 == old(h).log(),
            first == seq![Call::Open { path: path@, fd: fd as i64 }],
            h.log() == l0 + first + c.map_values(|b: Seq<u8>| Call::Read { fd, got: b }),
        decreases MAX_FILE - out@.len(),
    {
        tick(Tracked(b), 1);
        let n = h.read(fd, &mut buf);
        if n < 0 || n > CHUNK as i64 {
            h.close_fd(fd);
            proof {
                let w = cut_calls(path@, fd, c).push(Call::ReadErr { fd, r: n }).push(Call::Close { fd });
                assert(h.log().take(l0.len() as int) =~= l0);
                assert(h.log().skip(l0.len() as int) =~= w);
            }
            return (Err(Some(n)), Ghost((fd, c)));
        }
        let n = n as usize;
        if n == 0 {
            h.close_fd(fd);
            proof {
                assert(buf@.take(0) =~= Seq::<u8>::empty());
                assert(h.log() =~= l0 + file_calls(path@, fd, c));
            }
            assert(out@ == joined(c));
            assert(h.log() == l0 + file_calls(path@, fd, c));
            // the key's octets are in `out` alone (tr-43); every other way out of here ends the process
            wipe4096(&mut buf);
            assert(buf@ == zeroed(4096));
            return (Ok(out), Ghost((fd, c)));
        }
        if n > MAX_FILE - out.len() {
            h.close_fd(fd);
            proof {
                let c1 = c.push(buf@.take(n as int));
                assert(c1.drop_last() =~= c);
                let w = cut_calls(path@, fd, c1).push(Call::Close { fd });
                assert(h.log().take(l0.len() as int) =~= l0);
                assert(h.log().skip(l0.len() as int) =~= w);
            }
            return (Err(None), Ghost((fd, c)));
        }
        let ghost o0 = out@;
        let ghost b2 = b.n();
        let mut i: usize = 0;
        while i < n
            invariant
                b2 >= n,
                b2 - b.n() == i,
                i <= n <= CHUNK,
                o0.len() + n <= MAX_FILE,
                out@ == o0 + buf@.take(i as int),
            decreases n - i,
        {
            tick(Tracked(b), 1);
            out.push(buf[i]);
            i += 1;
            assert(out@ =~= o0 + buf@.take(i as int));
        }
        proof {
            let c1 = c.push(buf@.take(n as int));
            assert(c1.drop_last() =~= c);
            assert(h.log() =~= l0 + first + c1.map_values(|b: Seq<u8>| Call::Read { fd, got: b }));
            c = c1;
        }
    }
}

/// `l` is `l0` and then `whole` cut short, from the calls themselves.
proof fn lemma_cut(l0: Seq<Call>, l: Seq<Call>, whole: Seq<Call>)
    requires
        l0.len() < l.len() <= l0.len() + whole.len(),
        forall|i: int| 0 <= i < l0.len() ==> l[i] == l0[i],
        forall|i: int| l0.len() <= i < l.len() - 1 ==> #[trigger] l[i] == whole[i - l0.len()],
    ensures
        l.take(l0.len() as int) == l0,
        cut_short(l.skip(l0.len() as int), whole),
{
    assert(l.take(l0.len() as int) =~= l0);
    let n = l.skip(l0.len() as int);
    assert(n.drop_last() =~= whole.take(n.len() - 1));
}

/// The socket at `a`, its options set (`socket_calls`).
fn make_socket<S: Sys>(h: &mut Rec<S>, a: &loader::Addr) -> (r: Result<i32, Refusal>)
    ensures
        r matches Ok(fd) ==> final(h).log() == old(h).log() + socket_calls(fd, *a),
        r matches Err(e) ==> final(h).log().len() > old(h).log().len() && final(h).log().take(old(h).log().len() as int)
            == old(h).log() && allowed_socket_err(final(h).log().last(), e) && exists|fd: i32|
            cut_short(final(h).log().skip(old(h).log().len() as int), #[trigger] socket_calls(fd, *a)),
{
    let ghost l0 = h.log();
    let none = [0u8; 4];
    assert(none@ =~= no_link());
    let v4 = a.b[0] == 4;
    let s = h.socket(if v4 {
        AF_INET
    } else {
        AF_INET6
    });
    if s < 0 || s > i32::MAX as i64 {
            proof {
                lemma_cut(l0, h.log(), socket_calls(0, *a));
            }
            return Err(Refusal::Socket(s));
    }
    let fd = s as i32;
    let r = h.setsockopt(fd, IPPROTO_IP, IP_MTU_DISCOVER, PMTUDISC_PROBE);
    if r != 0 {
            proof {
                lemma_cut(l0, h.log(), socket_calls(fd, *a));
            }
            return Err(Refusal::Option(r));
    }
    if v4 {
        let r = h.setsockopt(fd, IPPROTO_IP, IP_PKTINFO, 1);
        if r != 0 {
            proof {
                lemma_cut(l0, h.log(), socket_calls(fd, *a));
            }
            return Err(Refusal::Option(r));
        }
    } else {
        let r = h.setsockopt(fd, IPPROTO_IPV6, IPV6_V6ONLY, 0);
        if r != 0 {
            proof {
                lemma_cut(l0, h.log(), socket_calls(fd, *a));
            }
            return Err(Refusal::Option(r));
        }
        let r = h.setsockopt(fd, IPPROTO_IPV6, IPV6_MTU_DISCOVER, PMTUDISC_PROBE);
        if r != 0 {
            proof {
                lemma_cut(l0, h.log(), socket_calls(fd, *a));
            }
            return Err(Refusal::Option(r));
        }
        let r = h.setsockopt(fd, IPPROTO_IPV6, IPV6_DONTFRAG, 1);
        if r != 0 {
            proof {
                lemma_cut(l0, h.log(), socket_calls(fd, *a));
            }
            return Err(Refusal::Option(r));
        }
        let r = h.setsockopt(fd, IPPROTO_IPV6, IPV6_RECVPKTINFO, 1);
        if r != 0 {
            proof {
                lemma_cut(l0, h.log(), socket_calls(fd, *a));
            }
            return Err(Refusal::Option(r));
        }
    }
    let (sa, len) = sockaddr_of(&a.b, &none);
    let r = h.bind(fd, &sa, len);
    if r != 0 {
            proof {
                lemma_cut(l0, h.log(), socket_calls(fd, *a));
            }
            return Err(Refusal::Bind(r));
    }
    proof {
        assert(none@ =~= no_link());
        assert(h.log() =~= l0 + socket_calls(fd, *a));
    }
    Ok(fd)
}

/// The descriptor that is ready once SIGTERM or SIGINT came (`signal_calls`).
fn watch_signals<S: Sys>(h: &mut Rec<S>) -> (r: (Result<i32, Refusal>, Ghost<(u64, u64)>))
    ensures
        r.0 matches Ok(fd) ==> final(h).log() == old(h).log() + signal_calls(fd, r.1@),
        r.0 matches Err(e) ==> final(h).log().len() > old(h).log().len() && final(h).log().take(old(h).log().len() as int)
            == old(h).log() && allowed_signal_err(final(h).log().last(), e) && cut_short(
            final(h).log().skip(old(h).log().len() as int),
            signal_calls(0, r.1@),
        ),
{
    let ghost l0 = h.log();
    assert((1u64 << 1) | (1u64 << 14) == 0x4002 && 1u64 << 1 == 0x2 && 1u64 << 14 == 0x4000) by (bit_vector);
    let intr = h.sigaction(SIGINT);
    if intr.0 != 0 {
        proof {
            lemma_cut(l0, h.log(), signal_calls(0, (0, 0)));
        }
        return (Err(Refusal::Signals(intr.0)), Ghost((0, 0)));
    }
    let term = h.sigaction(SIGTERM);
    if term.0 != 0 {
        proof {
            lemma_cut(l0, h.log(), signal_calls(0, (intr.1, 0)));
        }
        return (Err(Refusal::Signals(term.0)), Ghost((intr.1, 0)));
    }
    let ghost acts = (intr.1, term.1);
    let mask: u64 = match (intr.1 == SIG_IGN, term.1 == SIG_IGN) {
        (false, false) => 0x4002,
        (true, false) => 0x4000,
        (false, true) => 0x2,
        (true, true) => 0,
    };
    let r = h.sigblock(mask);
    if r != 0 {
        proof {
            lemma_cut(l0, h.log(), signal_calls(0, acts));
        }
        return (Err(Refusal::Signals(r)), Ghost(acts));
    }
    let r = h.signalfd(mask);
    if r < 0 || r > i32::MAX as i64 {
        proof {
            lemma_cut(l0, h.log(), signal_calls(0, acts));
        }
        return (Err(Refusal::Signals(r)), Ghost(acts));
    }
    assert(h.log() =~= l0 + signal_calls(r as i32, acts));
    (Ok(r as i32), Ghost(acts))
}

proof fn lemma_prefix(l0: Seq<Call>, f: Seq<Call>, l: Seq<Call>)
    requires
        l.len() > l0.len() + f.len(),
        l.take((l0.len() + f.len()) as int) == l0 + f,
    ensures
        l.skip(l0.len() as int).take(f.len() as int) == f,
        l.skip(l0.len() as int).skip(f.len() as int) == l.skip((l0.len() + f.len()) as int),
        l.skip(l0.len() as int).last() == l.last(),
{
    assert forall|i: int| 0 <= i < f.len() implies l[l0.len() + i] == f[i] by {
        assert(l.take((l0.len() + f.len()) as int)[l0.len() + i] == (l0 + f)[l0.len() + i]);
        assert(l.take((l0.len() + f.len()) as int)[l0.len() + i] == l[l0.len() + i]);
        assert((l0 + f)[l0.len() + i] == f[i]);
    }
    assert(l.skip(l0.len() as int).take(f.len() as int) =~= f);
    assert(l.skip(l0.len() as int).skip(f.len() as int) =~= l.skip((l0.len() + f.len()) as int));
}

/// The key file could not be read after the certificate's was: what `allowed_start_err` asks of the calls since `l0`.
proof fn lemma_key_failed(l0: Seq<Call>, l1: Seq<Call>, l: Seq<Call>, cert: Seq<u8>, fd: i32, c: Strs, key: Seq<u8>, r: Option<i64>)
    requires
        l1 == l0 + file_calls(cert, fd, c),
        l1.len() <= l.len(),
        l.take(l1.len() as int) == l1,
        allowed_file_err(key, l.skip(l1.len() as int), r),
    ensures
        after_file(cert, fd, c, l.skip(l0.len() as int)),
        allowed_file_err(key, l.skip(l0.len() as int).skip(file_calls(cert, fd, c).len() as int), r),
{
    let k = l1.len() - l0.len();
    let new = l.skip(l0.len() as int);
    assert(new.skip(k) =~= l.skip(l1.len() as int));
    assert(new.take(k) =~= file_calls(cert, fd, c)) by {
        assert forall|i: int| 0 <= i < k implies new.take(k)[i] == l1[l0.len() + i] by {
            assert(l.take(l1.len() as int)[l0.len() + i] == l[l0.len() + i]);
        }
    }
}

/// The files as the loader takes them, one per argument (`n`): the certificate's at `ci`, the key's at `ki`, the rest empty.
fn place(cert: Vec<u8>, key: Vec<u8>, ci: usize, ki: usize, n: usize, Tracked(b): Tracked<&mut Budget>) -> (files: Vec<Vec<u8>>)
    requires
        old(b).n() >= n,
    ensures
        old(b).n() - final(b).n() == n,
        files@.len() == n,
        forall|j: int| 0 <= j < n ==> (#[trigger] files@[j])@ == if j == ci {
            cert@
        } else if j == ki {
            key@
        } else {
            Seq::<u8>::empty()
        },
{
    let ghost (cb, kb) = (cert@, key@);
    let mut cert = Some(cert);
    let mut key = Some(key);
    let mut files: Vec<Vec<u8>> = Vec::with_capacity(n);
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n,
            old(b).n() >= n,
            old(b).n() - b.n() == i,
            files@.len() == i,
            i <= ci ==> (cert matches Some(b) && b@ == cb),
            i <= ki ==> (key matches Some(b) && b@ == kb),
            forall|j: int| 0 <= j < i ==> (#[trigger] files@[j])@ == if j == ci {
                cb
            } else if j == ki {
                kb
            } else {
                Seq::<u8>::empty()
            },
        decreases n - i,
    {
        tick(Tracked(b), 1);
        let f = if i == ci {
            cert.take()
        } else if i == ki {
            key.take()
        } else {
            None
        };
        files.push(
            match f {
                Some(b) => b,
                None => Vec::new(),
            },
        );
        i += 1;
    }
    files
}

/// Reads the two files the arguments name and makes the socket (`started`): the files, one per argument, the
/// socket, the signals' descriptor, and the calls made.
pub fn start<S: Sys>(h: &mut Rec<S>, argv: &Vec<Vec<u8>>) -> (r: Result<(Vec<Vec<u8>>, i32, i32, Ghost<Seq<Call>>), Refusal>)
    ensures
        r matches Ok(x) ==> final(h).log() == old(h).log() + x.3@ && started(strs(argv@), strs(x.0@), x.1, x.2, x.3@),
        r matches Err(e) ==> old(h).log().len() <= final(h).log().len() && final(h).log().take(old(h).log().len() as int)
            == old(h).log() && allowed_start_err(
            strs(argv@),
            final(h).log().skip(old(h).log().len() as int),
            e,
        ),
{
    let ghost l0 = h.log();
    let ghost sa = strs(argv@);
    let Tracked(mut lb) = mint(Ghost(x_start(sa)));
    let a = match args_x(argv.as_slice(), Tracked(&mut lb)) {
        Some(a) => a,
        None => {
            return Err(Refusal::Load(LoadErr::Usage));
        },
    };
    let at = match listen(argv.as_slice(), Tracked(&mut lb)) {
        Some(at) => at,
        None => {
            return Err(Refusal::Load(LoadErr::Address));
        },
    };
    let n = argv.len();
    proof {
        lemma_args_in(sa);
        lemma_tot_ge(sa, a.cert as int);
        lemma_tot_ge(sa, a.key as int);
    }
    let (cert, Ghost(cg)) = read_file(h, &argv[a.cert], Tracked(&mut lb));
    let cert = match cert {
        Ok(b) => b,
        Err(r) => {
            proof {
                let new = h.log().skip(l0.len() as int);
                assert(allowed_file_err(sa[a.cert as int], new, r));
            }
            return Err(Refusal::File { i: a.cert, r });
        },
    };
    let ghost l1 = h.log();
    let (key, Ghost(kg)) = read_file(h, &argv[a.key], Tracked(&mut lb));
    let key = match key {
        Ok(b) => b,
        Err(r) => {
            proof {
                lemma_key_failed(l0, l1, h.log(), sa[a.cert as int], cg.0, cg.1, sa[a.key as int], r);
            }
            return Err(Refusal::File { i: a.key, r });
        },
    };
    let ghost l2 = h.log();
    let ghost f = file_calls(sa[a.cert as int], cg.0, cg.1) + file_calls(sa[a.key as int], kg.0, kg.1);
    assert(l2 =~= l0 + f);
    let sock = match make_socket(h, &at) {
        Ok(s) => s,
        Err(e) => {
            proof {
                let new = h.log().skip(l0.len() as int);
                let fd = choose|fd: i32| cut_short(h.log().skip(l2.len() as int), #[trigger] socket_calls(fd, at));
                lemma_prefix(l0, f, h.log());
                assert(unmade(sa, new, e, cg.0, cg.1, kg.0, kg.1, fd, (0, 0)));
            }
            return Err(e);
        },
    };
    let ghost l3 = h.log();
    let (sig, Ghost(acts)) = watch_signals(h);
    let sig = match sig {
        Ok(s) => s,
        Err(e) => {
            proof {
                let new = h.log().skip(l0.len() as int);
                assert(l3 =~= l0 + (f + socket_calls(sock, at)));
                lemma_prefix(l0, f + socket_calls(sock, at), h.log());
                assert(unmade(sa, new, e, cg.0, cg.1, kg.0, kg.1, sock, acts));
            }
            return Err(e);
        },
    };
    let files = place(cert, key, a.cert, a.key, n, Tracked(&mut lb));
    let ghost calls = file_calls(argv@[a.cert as int]@, cg.0, cg.1) + file_calls(argv@[a.key as int]@, kg.0, kg.1) + socket_calls(
        sock,
        at,
    ) + signal_calls(sig, acts);
    proof {
        assert(h.log() =~= l0 + calls);
        assert(files_ok(sa, strs(files@), cg.1, kg.1));
        assert(sa[a@.cert] == argv@[a.cert as int]@ && sa[a@.key] == argv@[a.key as int]@);
        assert(started_by(sa, strs(files@), sock, sig, calls, cg.0, cg.1, kg.0, kg.1, acts));
        assert(started(strs(argv@), strs(files@), sock, sig, calls));
        assert(h.log() == old(h).log() + calls);
    }
    Ok((files, sock, sig, Ghost(calls)))
}

// =====================================================================================================================
// The turns' Io
// =====================================================================================================================

/// The `Io` a turn runs over: the calls a turn makes (`Turns`, whose invariant says that no later one opens, configures or
/// binds anything) and what the operator asked.
pub struct Host<S: Sys> {
    pub t: Turns<S>,
    /// No wait goes past this (`Io::wake_by`).
    pub until: Option<u64>,
}

/// The monotone clock in µs, held at the ends of `u64`.
pub open spec fn micros(s: i64, ns: i64) -> int {
    let us = (if s < 0 { 0 } else { s as int }) * 1_000_000 + (if ns < 0 { 0 } else { ns as int }) / 1000;
    if us > u64::MAX { u64::MAX as int } else { us }
}

fn micros_x(s: i64, ns: i64) -> (r: u64)
    ensures
        r == micros(s, ns),
{
    let s = if s < 0 {
        0
    } else {
        s as u128
    };
    let ns = if ns < 0 {
        0
    } else {
        ns as u128
    };
    let us = s * 1_000_000 + ns / 1000;
    if us > u64::MAX as u128 {
        u64::MAX
    } else {
        us as u64
    }
}

/// How long to wait at `now` for a deadline `t`, as ppoll takes it: to the µs, and no time once it has passed.
fn wait_of(now: u64, t: u64) -> (r: (i64, i64))
    ensures
        0 <= r.1 < 1_000_000_000,
        r.0 >= 0,
        r.1 % 1000 == 0,
        r.0 * 1_000_000 + r.1 / 1000 == if t > now { t - now } else { 0 },
{
    let d = if t > now {
        t - now
    } else {
        0
    };
    let s = d / 1_000_000;
    let us = d % 1_000_000;
    assert(us * 1000 / 1000 == us);
    (s as i64, (us * 1000) as i64)
}

/// `recvmsg` was the last call, and it gave `d` from `from` (`sockaddr_addr`, `ctl_local`).
pub open spec fn received(l: Seq<Call>, sock: i32, d: Seq<u8>, from: Addr) -> bool {
    &&& l.len() > 0
    &&& l.last() matches Call::Recv { fd, sa, ctl, d: got } && fd == sock && got == d && sockaddr_addr(sa) == Some(
        (from.b@, from.link@),
    ) && ctl_local(ctl) == Some(from.local@) && answers(sa, from)
}

/// What is sent to `from` goes back to the socket address `sa` it came from (its family, port, address and link), and from
/// the address it came to.
pub open spec fn answers(sa: Seq<u8>, from: Addr) -> bool {
    let b = sockaddr_bytes(from.b@, from.link@);
    let v4 = from.b@[0] == 4;
    &&& if sa[0] == 2 {
        v4 && b.take(8) == sa.take(8)
    } else {
        !v4 && b.take(4) == sa.take(4) && b.skip(8) == sa.subrange(8, 28)
    }
    &&& (v4 ==> from.local@.take(12) == v4_prefix()) ==> ctl_local(ctl_bytes(v4, from.local@)) == Some(from.local@)
}

/// `sendmsg` of `d` to `to`'s peer, from `to`'s own address on `to`'s link.
pub open spec fn send_call(fd: i32, to: Addr, d: Seq<u8>, r: i64) -> Call {
    Call::Send { fd, sa: sockaddr_bytes(to.b@, to.link@), ctl: ctl_bytes(to.b@[0] == 4, to.local@), d, r }
}

pub open spec fn clock_call(t: (i64, i64)) -> Call {
    Call::Clock { r: t }
}

/// `l`, then one `getrandom` for each chunk of `got`.
pub open spec fn random_calls(l: Seq<Call>, got: Strs) -> Seq<Call> {
    l + got.map_values(|b: Seq<u8>| Call::Random { got: b })
}

/// The earlier of two deadlines, `None` being none.
pub open spec fn earlier(a: Option<u64>, b: Option<u64>) -> Option<u64> {
    match (a, b) {
        (Some(x), Some(y)) => Some(if x < y { x } else { y }),
        (Some(x), None) => Some(x),
        (None, y) => y,
    }
}

/// From `a` to `b` one wait: without a limit when there is no deadline, else for the µs from the clock read just before it
/// to the deadline.
pub open spec fn waited(a: Seq<Call>, b: Seq<Call>, until: Option<u64>) -> bool {
    match until {
        None => b.len() > a.len() && (b[a.len() as int] matches Call::Wait { timeout, .. } && timeout is None),
        Some(t) => b.len() > a.len() + 1 && (b[a.len() as int] matches Call::Clock { r } && b[a.len() + 1int] matches Call::Wait {
            timeout,
            ..
        } && timeout matches Some(w) && w.0 * 1_000_000 + w.1 / 1000 == if t > micros(r.0, r.1) {
            t - micros(r.0, r.1)
        } else {
            0
        }),
    }
}

proof fn lemma_waited_more(a: Seq<Call>, b: Seq<Call>, c: Seq<Call>, until: Option<u64>)
    requires
        waited(a, b, until),
        c.len() > b.len(),
        c.take(b.len() as int) == b,
    ensures
        waited(a, c, until),
{
    assert(c[a.len() as int] == c.take(b.len() as int)[a.len() as int]);
    if until is Some {
        assert(c[a.len() + 1int] == c.take(b.len() as int)[a.len() + 1int]);
    }
}

impl<S: Sys> Io for Host<S> {
    open spec fn origin(&self) -> Began {
        self.t.began()
    }

    open spec fn asked(&self) -> bool {
        asked(self.t.log(), self.t.sig())
    }

    open spec fn seen(&self) -> Seen {
        seen_by(self.t.log())
    }

    fn recv(&mut self, buf: &mut [u8; MAX_RECV], wait_until: Option<u64>, Tracked(b): Tracked<&mut Budget>) -> (r: Option<(
        usize,
        Addr,
    )>)
        ensures
            final(self).t.same(&old(self).t),
            turned(old(self).t.log(), final(self).t.log(), old(self).t.sock()),
            // what it returns is what the last call gave: the datagram, its sender, the address it came to
            r matches Some((len, from)) ==> len <= MAX_RECV && received(final(self).t.log(), old(self).t.sock(), final(buf)@.take(
                len as int,
            ), from),
            // and it waited for the socket until the earlier of the two deadlines, no longer
            waited(old(self).t.log(), final(self).t.log(), earlier(wait_until, old(self).until)),
            final(self).until == old(self).until,
    {
        broadcast use {group_wire, lemma_asked_more};

        let ghost want = earlier(wait_until, self.until);
        let ghost l0 = self.t.log();
        proof {
            lemma_turned_refl(l0, self.t.sock());
        }
        let wait_until = match (wait_until, self.until) {
            (Some(a), Some(b)) => Some(if a < b { a } else { b }),
            (Some(a), None) => Some(a),
            (None, u) => u,
        };
        assert(wait_until == want);
        let timeout = match wait_until {
            Some(t) => {
                let now = self.clock();
                Some(wait_of(now, t))
            },
            None => None,
        };
        let ghost l1 = self.t.log();
        let ghost mut aq: Ask;
        let w = self.t.wait(timeout);
        proof {
            lemma_turned_push(l0, l1, self.t.sock(), self.t.log().last());
            assert(waited(l0, self.t.log(), want));
            if want is Some {
                let r = l1.last()->Clock_r;
                assert(l1 == l0.push(clock_call(r)));
                lemma_reads_wait(l0, r, self.t.log().last());
            }
            lemma_asks_push(l1, self.t.log().last());
            assert(reads(self.t.log()) == reads(l0));
            aq = asks(self.t.log()).last();
            assert(seen_by(self.t.log()) == seen_by(l0).asked(aq));
        }
        if w.0 <= 0 {
            return None;
        }
        if w.1 == 0 {
            return None;
        }
        let ghost l2 = self.t.log();
        let mut sa = [0u8; SA_MAX];
        let mut ctl = [0u8; CTL_MAX];
        let (len, sl, cl) = self.t.recvmsg(buf, &mut sa, &mut ctl);
        proof {
            lemma_turned_push(l0, l2, self.t.sock(), recv_call(self.t.sock(), buf@, sa@, ctl@, (len, sl, cl)));
            assert(self.t.log().take(l2.len() as int) =~= l2);
            lemma_waited_more(l0, l2, self.t.log(), want);
            lemma_asks_push(l2, self.t.log().last());
            assert(asks(l0).push(aq).drop_last() =~= asks(l0));
        }
        if len < 0 || len > MAX_RECV as i64 {
            return None;
        }
        match (addr_from(&sa, sl), local_from(&ctl, cl, Tracked(b))) {
            (Some((b, link)), Some(local)) => {
                proof {
                    lemma_sockaddr_back(sa@.take(sl as int));
                    if b@[0] == 4 ==> local@.take(12) == v4_prefix() {
                        lemma_ctl_back(b@[0] == 4, local@);
                    }
                }
                Some((len as usize, Addr { b, local, link }))
            },
            _ => None,
        }
    }

    fn send(&mut self, d: &[u8], to: Addr) -> (r: bool)
        ensures
            final(self).t.same(&old(self).t),
            turned(old(self).t.log(), final(self).t.log(), old(self).t.sock()),
            // one call: these bytes, to the peer, from the address it used
            exists|k: i64|
                final(self).t.log() == old(self).t.log().push(#[trigger] send_call(old(self).t.sock(), to, d@, k)) && r == (k
                    == d@.len()),
            final(self).until == old(self).until,
    {
        broadcast use {group_wire, lemma_asked_more};

        let ghost l0 = self.t.log();
        let (sa, len) = sockaddr_of(&to.b, &to.link);
        let (ctl, cl) = ctl_of(to.b[0] == 4, &to.local);
        let r = self.t.sendmsg(d, &sa, len, &ctl, cl);
        proof {
            lemma_turned_refl(l0, self.t.sock());
            lemma_turned_push(l0, l0, self.t.sock(), send_call(self.t.sock(), to, d@, r));
            lemma_seen_push(l0, send_call(self.t.sock(), to, d@, r));
            lemma_asks_skip(l0, send_call(self.t.sock(), to, d@, r));
        }
        r >= 0 && r as u64 == d.len() as u64
    }

    fn clock(&mut self) -> (r: u64)
        ensures
            final(self).t.same(&old(self).t),
            turned(old(self).t.log(), final(self).t.log(), old(self).t.sock()),
            exists|t: (i64, i64)|
                final(self).t.log() == old(self).t.log().push(#[trigger] clock_call(t)) && r == micros(t.0, t.1),
            final(self).until == old(self).until,
    {
        broadcast use {group_wire, lemma_asked_more};

        let ghost l0 = self.t.log();
        let (s, ns) = self.t.clock();
        proof {
            lemma_turned_refl(l0, self.t.sock());
            lemma_turned_push(l0, l0, self.t.sock(), clock_call((s, ns)));
            lemma_reads_clock(l0, (s, ns));
        }
        micros_x(s, ns)
    }

    /// The pool, `RAND_CHUNK` bytes a call. There is no fallback: without fresh bytes the process ends.
    fn random(&mut self, out: &mut [u8; RAND_POOL], Tracked(b): Tracked<&mut Budget>)
        ensures
            final(self).t.same(&old(self).t),
            turned(old(self).t.log(), final(self).t.log(), old(self).t.sock()),
            // the pool is the kernel's bytes, each used once
            exists|got: Strs| #[trigger]
                random_calls(old(self).t.log(), got) == final(self).t.log() && joined(got).len() >= RAND_POOL && final(out)@
                    == joined(got).take(RAND_POOL as int),
            final(self).until == old(self).until,
    {
        broadcast use {group_wire, lemma_asked_more};

        let ghost l0 = self.t.log();
        let ghost sock = self.t.sock();
        let ghost mut got: Strs = Seq::empty();
        proof {
            lemma_turned_refl(l0, sock);
        }
        let mut at: usize = 0;
        while at < RAND_POOL
            invariant
                at <= RAND_POOL,
                self.t.sock() == sock && self.t.same(&old(self).t),
                self.until == old(self).until,
                turned(l0, self.t.log(), sock),
                self.t.log() == random_calls(l0, got),
                sends(self.t.log()) == sends(l0) && gets(self.t.log()) == gets(l0),
                joined(got).len() >= at,
                at < RAND_POOL ==> joined(got).len() == at,
                joined(got).len() == got.len() * RAND_CHUNK,
                got.len() > 0 ==> (got.len() - 1) * RAND_CHUNK < RAND_POOL,
                out@.take(at as int) == joined(got).take(at as int),
                b.n() + 2 * at >= X_RANDOM,
                0 <= old(b).n() - b.n() <= 2 * at,
            decreases RAND_POOL - at,
        {
            tick(Tracked(b), 1);
            let mut v = [0u8; RAND_CHUNK];
            let ghost l1 = self.t.log();
            let r = self.t.getrandom(&mut v);
            proof {
                lemma_turned_push(l0, l1, sock, self.t.log().last());
                lemma_sends_push(l1, self.t.log().last());
                lemma_gets_push(l1, self.t.log().last());
            }
            if r != RAND_CHUNK as i64 {
                self.t.write(b"server: getrandom failed\n");
                self.t.stop_failed();
            }
            let ghost at0 = at;
            let ghost j0 = joined(got);
            proof {
                assert(random_calls(l0, got).push(Call::Random { got: v@ }) =~= random_calls(l0, got.push(v@)));
                let g0 = got;
                got = got.push(v@);
                assert(got.last() == v@);
                assert(got.drop_last() =~= g0);
                assert(joined(got) =~= j0 + v@);
            }
            let mut j: usize = 0;
            while j < RAND_CHUNK && at < RAND_POOL
                invariant
                    j <= RAND_CHUNK,
                    at0 < RAND_POOL,
                    at0 + j == at <= RAND_POOL,
                    j0.len() == at0,
                    out@.take(at as int) == (j0 + v@).take(at as int),
                    0 <= old(b).n() - b.n() <= at + at0 + 1,
                    b.n() + at + at0 + 1 >= X_RANDOM,
                decreases RAND_CHUNK - j,
            {
                tick(Tracked(b), 1);
                out[at] = v[j];
                assert(out@.take(at + 1) =~= out@.take(at as int).push(v@[j as int]));
                assert((j0 + v@).take(at + 1) =~= (j0 + v@).take(at as int).push(v@[j as int]));
                at += 1;
                j += 1;
            }
            // `out` holds them now (tr-43)
            wipe256(&mut v);
            assert(v@ == zeroed(256));
        }
        proof {
            assert(got.len() == DRAWS);
            lemma_pools_drawn(l0, got);
            assert(out@ =~= out@.take(RAND_POOL as int));
        }
    }

    fn stopped(&mut self) -> (r: bool)
        ensures
            *final(self) == *old(self),
    {
        self.t.stopped()
    }

    fn wake_by(&mut self, t: u64)
        ensures
            final(self).t.same(&old(self).t),
            final(self).t.log() == old(self).t.log(),
    {
        broadcast use {group_wire, lemma_asked_more};

        self.until = Some(t);
    }

    fn log(&mut self, line: &[u8])
        ensures
            final(self).until == old(self).until,
            final(self).t.same(&old(self).t),
            turned(old(self).t.log(), final(self).t.log(), old(self).t.sock()),
    {
        broadcast use {group_wire, lemma_asked_more};

        let mut v: Vec<u8> = Vec::new();
        v.extend_from_slice(line);
        v.push(10);
        let ghost l0 = self.t.log();
        self.t.write(v.as_slice());
        proof {
            lemma_turned_refl(l0, self.t.sock());
            lemma_turned_push(l0, l0, self.t.sock(), Call::Write { fd: 2, d: v@ });
        }
    }
}

// =====================================================================================================================
// The process
// =====================================================================================================================

/// `-n` in decimal: an errno, or whatever else the call returned, held at 0.
fn put_errno(out: &mut Vec<u8>, r: i64, Tracked(b): Tracked<&mut Budget>)
    requires
        old(b).n() >= 40,
    ensures
        0 <= old(b).n() - final(b).n() <= 40,
{
    let mut n: u64 = if r < 0 && r > i64::MIN {
        (-r) as u64
    } else {
        0
    };
    let mut d = [0u8; 20];
    let mut k: usize = 20;
    loop
        invariant
            k <= 20,
            old(b).n() >= 40,
            old(b).n() - b.n() == 20 - k,
        decreases k,
    {
        if k == 0 {
            break ;
        }
        tick(Tracked(b), 1);
        k -= 1;
        d[k] = 48 + (n % 10) as u8;
        n = n / 10;
        if n == 0 {
            break ;
        }
    }
    while k < 20
        invariant
            k <= 20,
            old(b).n() >= 40,
            0 <= old(b).n() - b.n() <= 20 + k,
        decreases 20 - k,
    {
        tick(Tracked(b), 1);
        out.push(d[k]);
        k += 1;
    }
}

/// `refusal_line`'s ticks: the argument it names, an errno's digits.
pub open spec fn c_refusal(e: Refusal, argv: Seq<Vec<u8>>) -> nat {
    40 + if e is File && e->i < argv.len() { argv[e->i as int]@.len() } else { 0 }
}

/// The line that tells the operator why the server does not start.
fn refusal_line(e: &Refusal, argv: &Vec<Vec<u8>>, Tracked(b): Tracked<&mut Budget>) -> (v: Vec<u8>)
    requires
        old(b).n() >= c_refusal(*e, argv@),
    ensures
        0 <= old(b).n() - final(b).n() <= c_refusal(*e, argv@),
{
    let mut v: Vec<u8> = Vec::new();
    v.extend_from_slice(b"server: ");
    match e {
        Refusal::Load(e) => v.extend_from_slice(load_text(e)),
        Refusal::File { i, r } => {
            v.extend_from_slice(b"cannot read ");
            if *i < argv.len() {
                if argv[*i].len() > 0 {
                    tick(Tracked(b), argv[*i].len() as u64);
                }
                v.extend_from_slice(argv[*i].as_slice());
            }
            match r {
                Some(r) => {
                    v.extend_from_slice(b": errno ");
                    put_errno(&mut v, *r, Tracked(b));
                },
                None => v.extend_from_slice(b": longer than 1 MiB"),
            }
        },
        Refusal::Socket(r) => {
            v.extend_from_slice(b"cannot make a UDP socket: errno ");
            put_errno(&mut v, *r, Tracked(b));
        },
        Refusal::Option(r) => {
            v.extend_from_slice(b"cannot set the socket's options (don't fragment, IPv4 peers): errno ");
            put_errno(&mut v, *r, Tracked(b));
        },
        Refusal::Bind(r) => {
            v.extend_from_slice(b"cannot bind the address: errno ");
            put_errno(&mut v, *r, Tracked(b));
        },
        Refusal::Signals(r) => {
            v.extend_from_slice(b"cannot watch for SIGTERM and SIGINT: errno ");
            put_errno(&mut v, *r, Tracked(b));
        },
    }
    v.push(10);
    v
}

/// The clause each `LoadErr` names (`loader::load::LoadErr`), for the operator.
fn load_text(e: &LoadErr) -> &'static [u8] {
    match e {
        LoadErr::Usage => b"usage: os --cert FILE --key FILE [ADDRESS]",
        LoadErr::Address => b"ADDRESS is not A.B.C.D:PORT or [IPV6]:PORT",
        LoadErr::CertFile => b"the certificate file is not PEM holding CERTIFICATE blocks and nothing else",
        LoadErr::KeyFile => b"the key file is not PEM holding one PRIVATE KEY block (and, for RSA, one RSA KEY CERTIFICATE block)",
        LoadErr::KeyFormat => b"the private key is not PKCS#8 holding an EC or a two-prime RSA key",
        LoadErr::KeyAlgorithm => b"the private key is neither P-256 nor RSA",
        LoadErr::KeyRange => b"the P-256 private key is out of range",
        LoadErr::RsaKey => b"the RSA key is not consistent or not 2048 to 4096 bits",
        LoadErr::RsaPrimality => b"the RSA KEY CERTIFICATE does not prove the key's primes",
        LoadErr::CertFormat => b"a certificate is not DER X.509",
        LoadErr::CertVersion => b"the server's certificate is not X.509 version 3",
        LoadErr::CertKeyUsage => b"the server's certificate has a keyUsage without digitalSignature",
        LoadErr::CertKeyMismatch => b"the server's certificate does not hold the private key's public key",
        LoadErr::ChainOrder => b"a certificate does not certify the one before it",
        LoadErr::CertSignature => b"a certificate is signed with an algorithm TLS 1.3 does not name",
        LoadErr::ChainSize => b"the certificate chain is too long",
        LoadErr::CertName => b"the server's certificate names no DNS name or IP address (subjectAltName)",
    }
}

/// Start-up's refusal `e`, after the calls `l1` (the first gave the arguments) and the line written: `not_served`.
proof fn lemma_start_refused(argv: Strs, l1: Seq<Call>, l: Seq<Call>, e: Refusal)
    requires
        1 <= l1.len(),
        l1[0] == Call::Args(argv),
        allowed_start_err(argv, l1.skip(1), e),
        l.len() == l1.len() + 1,
        l.drop_last() == l1,
        l.last() is Write && l.last()->Write_fd == 2,
    ensures
        not_served(l),
{
    assert(l.drop_last()[0] == l[0]);
    assert(l.subrange(1, l.len() - 1) =~= l1.skip(1));
}

/// **The process**: the arguments, start-up, the server's turns. The result is the exit code and every system call made
/// (`served`, `not_served`).
pub fn program<S: Sys>(s: S) -> (r: (i32, Ghost<Seq<Call>>))
    ensures
        r.0 == 0 || r.0 == 1,
        r.0 == 0 ==> served(r.1@),
        r.0 == 1 ==> not_served(r.1@),
{
    let mut h = Rec::new(s);
    let argv = h.args();
    let ghost l0 = h.log();
    let ghost sa = strs(argv@);
    proof {
        assert(l0 =~= seq![Call::Args(sa)]);
    }
    let (mut files, sock, sig, Ghost(calls)) = match start(&mut h, &argv) {
        Ok(x) => x,
        Err(e) => {
            let ghost l1 = h.log();
            let Tracked(mut wb) = mint(Ghost(c_refusal(e, argv@)));
            h.write(2, refusal_line(&e, &argv, Tracked(&mut wb)).as_slice());
            let ghost l = h.log();
            proof {
                assert(l1[0] == l1.take(1)[0]);
                assert(l.drop_last() =~= l1);
                lemma_start_refused(sa, l1, l, e);
            }
            return (1, Ghost(l));
        },
    };
    let ghost b = Began { argv: sa, files: strs(files@), calls, loaded: false };
    proof {
        assert(h.log() =~= b.log());
        assert(b.ok(sock, sig));
        lemma_begun_quiet(b, sock, sig);
    }
    let mut io = Host { t: Turns::begin(h, sock, sig, Ghost(b)), until: None };
    let mut cfg: Option<ServerConfig> = None;
    // start-up's bound (`x_boot`): the arguments and files in, once
    let Tracked(mut sb) = mint(Ghost(x_boot(strs(argv@), strs(files@))));
    proof {
        assert(strs(argv@) =~= argv@.map_values(|v: Vec<u8>| v@));
        assert(strs(files@) =~= files@.map_values(|v: Vec<u8>| v@));
    }
    let booted = Server::<ShippedUnits<'_>>::boot(argv.as_slice(), files.as_slice(), true, &mut io, &mut cfg, Tracked(&mut sb));
    // the key file's octets are done with (tr-43): the configuration has its own key
    let Tracked(mut fb) = mint(Ghost(files@.len() + tot(files.deep_view())));
    loader::load::forget_files(&mut files, Tracked(&mut fb));
    let ghost (sock, sig) = (io.t.sock(), io.t.sig());
    let _ = io.t.history();
    match booted {
        Ok(s) => {
            let mut io = Host { t: io.t.loaded(), until: io.until };
            let ghost cfg = s.cfg_spec();
            let end = crate::run(s, &mut io);
            let l = io.t.history();
            proof {
                end.lemma_held_one();
                lemma_turns_fair(l@, end.sched(), end.view(), end.next_spec());
                lemma_datagrams(end.hist(), cfg);
                assert(served_by(l@, io.t.began(), io.t.sock(), io.t.sig(), end.hist(), cfg, end.held_spec()));
            }
            (0, l)
        },
        Err(None) => {
            proof {
                assert(false);
            }
            (1, io.t.history())
        },
        Err(Some(e)) => {
            let e2 = Refusal::Load(e);
            let Tracked(mut wb) = mint(Ghost(c_refusal(e2, argv@)));
            io.t.write(refusal_line(&e2, &argv, Tracked(&mut wb)).as_slice());
            let ghost l = io.t.log();
            proof {
                assert(b.ok(sock, sig) && turned(b.log(), l, sock) && allowed_load_err(b.argv, b.files, e));
            }
            (1, Ghost(l))
        },
    }
}

} // verus!

// What the kernel does for the socket. The calls are proved: `started` is every option set and `turned` says no later call
// sets one, so the server asks for no ICMP error (IP_RECVERR), no ECN field (IP_RECVTOS) and no flow label.
//= https://www.rfc-editor.org/rfc/rfc9000#section-14
//= type=exception
//= reason=Every datagram is at most MAX_DATAGRAM, and a path that fails the 1200-byte probe gets only probes and CONNECTION_CLOSE (3d2's P17 gate, Paths::mtu_failed in conn.rs).
//# QUIC MUST NOT be used if the network path cannot support a
//# maximum datagram size of at least 1200 bytes.

//= https://www.rfc-editor.org/rfc/rfc9000#section-9.7
//= type=exception
//= reason=The server sets no flow label (option_calls, sockaddr_bytes); any label is the kernel's (carryover sc-cf-shell-exceptions).
//# The flow label generation MUST be designed to minimize the chances of
//# linkability with a previously used flow label, as a stable flow label
//# would enable correlating activity on multiple paths; see Section 9.5.

//= https://www.rfc-editor.org/rfc/rfc9000#section-14.2.1
//= type=exception
//= reason=The server asks for no ICMP error (started, turned), and with PMTUDISC_PROBE set the kernel ignores ICMP's PMTU for our sends (carryover sc-cf-shell-exceptions).
//# An endpoint MUST ignore an ICMP message that claims the PMTU has
//# decreased below QUIC's smallest allowed maximum datagram size.

//= https://www.rfc-editor.org/rfc/rfc9000#section-14.2.1
//= type=exception
//= reason=The server asks for no ICMP error (started, turned), and with PMTUDISC_PROBE set the kernel ignores ICMP's PMTU for our sends (carryover sc-cf-shell-exceptions).
//# ICMP message validation MUST include matching IP addresses and UDP
//# ports [RFC8085] and, when possible, connection IDs to an active QUIC
//# session.

//= https://www.rfc-editor.org/rfc/rfc9000#section-14.2.1
//= type=exception
//= reason=The server asks for no ICMP error (started, turned), and with PMTUDISC_PROBE set the kernel ignores ICMP's PMTU for our sends (carryover sc-cf-shell-exceptions).
//# An endpoint MUST NOT increase the PMTU based on ICMP messages; see
//# Item 6 in Section 3 of [DPLPMTUD].
