//! The system calls a turn makes. `Turns` takes the `Sys` over from start-up's `Rec` (`Turns::begin`) and has no method
//! that opens, configures or binds anything: each is one call, on the server's socket where it takes one, and its record.
//! `Past`, the record, has the type invariant `Past::since`, so from start-up to the end of the process the calls are
//! start-up's and then turns' (`turned`), whatever generic code does with the `Io` over it.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::course::{before_wait, most_sent, on_course, underway};
#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::host::{cut_off, lemma_turned_push, lemma_turned_refl, line_call, not_served, turn_call, turned};
use crate::host::Began;
use crate::sys::*;
use crate::theorem::MAX_RECV;
#[cfg(verus_keep_ghost)]  // a spec fn: erased in a plain build
use crate::wire::seen_by;

verus! {

pub open spec fn wait_call(fd: i32, sig: i32, timeout: Option<(i64, i64)>, r: (i64, i16, i16)) -> Call {
    Call::Wait { fd, sig, timeout, r }
}

/// Every call the process made, with the two descriptors start-up made.
pub struct Past {
    log: Ghost<Seq<Call>>,
    began: Ghost<Began>,
    sock: i32,
    sig: i32,
    /// The stop signals' descriptor was ready once.
    stop: bool,
}

/// Among the calls `l` is a wait after which `sig`, the stop signals' descriptor, was ready: the operator asked for the stop.
pub open spec fn asked(l: Seq<Call>, sig: i32) -> bool {
    exists|i: int| 0 <= i < l.len() && stop_seen(#[trigger] l[i], sig)
}

pub open spec fn stop_seen(c: Call, sig: i32) -> bool {
    c matches Call::Wait { sig: s, r, .. } && s == sig && r.0 > 0 && r.2 != 0
}

/// More calls take nothing back.
pub broadcast proof fn lemma_asked_more(a: Seq<Call>, b: Seq<Call>, sock: i32, sig: i32)
    requires
        #[trigger] turned(a, b, sock),
        #[trigger] asked(a, sig),
    ensures
        asked(b, sig),
{
    let i = choose|i: int| 0 <= i < a.len() && stop_seen(#[trigger] a[i], sig);
    assert(b[i] == a[i]);
}

impl Past {
    #[verifier::type_invariant]
    closed spec fn since(self) -> bool {
        &&& self.began@.ok(self.sock, self.sig)
        &&& turned(self.began@.log(), self.log@, self.sock)
        &&& self.stop ==> asked(self.log@, self.sig)
    }
}

pub struct Turns<S: Sys> {
    s: S,
    past: Past,
}

impl<S: Sys> Turns<S> {
    /// Every call made, in order, start-up's included.
    pub closed spec fn log(&self) -> Seq<Call> {
        self.past.log@
    }

    /// What start-up did.
    pub closed spec fn began(&self) -> Began {
        self.past.began@
    }

    /// The server's socket.
    pub closed spec fn sock(&self) -> i32 {
        self.past.sock
    }

    /// The descriptor that is ready once a stop signal came.
    pub closed spec fn sig(&self) -> i32 {
        self.past.sig
    }

    /// The same process.
    pub open spec fn same(&self, old: &Self) -> bool {
        &&& self.began() == old.began()
        &&& self.sock() == old.sock()
        &&& self.sig() == old.sig()
    }

    /// Start-up is over: from here on only a turn's calls.
    pub fn begin(h: Rec<S>, sock: i32, sig: i32, Ghost(b): Ghost<Began>) -> (r: Self)
        requires
            b.ok(sock, sig),
            h.log() == b.log(),
        ensures
            r.log() == b.log(),
            r.began() == b,
            r.sock() == sock,
            r.sig() == sig,
    {
        proof {
            lemma_turned_refl(b.log(), sock);
        }
        let ghost l = h.log();
        Turns { s: h.into_sys(), past: Past { log: Ghost(l), began: Ghost(b), sock, sig, stop: false } }
    }

    /// The loader took the configuration.
    pub fn loaded(self) -> (r: Self)
        requires
            (Began { loaded: true, ..self.began() }).ok(self.sock(), self.sig()),
        ensures
            r.log() == self.log(),
            r.began() == (Began { loaded: true, ..self.began() }),
            r.sock() == self.sock(),
            r.sig() == self.sig(),
    {
        let Turns { s, past } = self;
        proof {
            use_type_invariant(&past);
        }
        let Past { log, began, sock, sig, stop } = past;
        let ghost b = Began { loaded: true, ..began@ };
        assert(b.log() == began@.log());
        Turns { s, past: Past { log, began: Ghost(b), sock, sig, stop } }
    }

    /// Every call so far, for a statement about the whole process: start-up's, then turns'.
    pub fn history(&self) -> (l: Ghost<Seq<Call>>)
        ensures
            l@ == self.log(),
            self.began().ok(self.sock(), self.sig()),
            turned(self.began().log(), self.log(), self.sock()),
    {
        proof {
            use_type_invariant(&self.past);
        }
        Ghost(self.past.log@)
    }

    /// The stop signals' descriptor was ready once, so a wait leaves it out.
    pub closed spec fn quiet(&self) -> bool {
        self.past.stop
    }

    /// Whether the stop signals' descriptor was ready once.
    pub fn stopped(&self) -> (r: bool)
        ensures
            r ==> asked(self.log(), self.sig()),
    {
        proof {
            use_type_invariant(&self.past);
        }
        self.past.stop
    }

    fn note(&mut self, Ghost(c): Ghost<Call>, stop: bool)
        requires
            turn_call(c, old(self).sock()),
            stop ==> stop_seen(c, old(self).sig()),
        ensures
            final(self).log() == old(self).log().push(c),
            final(self).same(old(self)),
    {
        proof {
            use_type_invariant(&self.past);
            lemma_turned_push(self.past.began@.log(), self.past.log@, self.past.sock, c);
            let l = self.past.log@.push(c);
            if self.past.stop {
                lemma_turned_refl(self.past.log@, self.past.sock);
                lemma_turned_push(self.past.log@, self.past.log@, self.past.sock, c);
                lemma_asked_more(self.past.log@, l, self.past.sock, self.past.sig);
            }
            if stop {
                assert(stop_seen(l[l.len() - 1], self.past.sig));
            }
        }
        self.past = Past {
            log: Ghost(self.past.log@.push(c)),
            began: Ghost(self.past.began@),
            sock: self.past.sock,
            sig: self.past.sig,
            stop: self.past.stop || stop,
        };
    }

    /// Waits for the socket and, until it was ready once, for the stop signals' descriptor (it stays ready).
    /// **Every wait is asked for by a server on course** (`course::on_course`): all calls before it, with their results, are those of a history
    /// that the master statement holds of, whether or not the process ever ends.
    pub fn wait_on_course(&mut self, timeout: Option<(i64, i64)>) -> (r: (i64, i16, i16))
        requires
            on_course(old(self).began(), seen_by(before_wait(old(self).log(), timeout), old(self).sig())),
        ensures
            final(self).same(old(self)),
            final(self).log() == old(self).log().push(
                wait_call(
                    old(self).sock(),
                    if old(self).quiet() {
                        -1i32
                    } else {
                        old(self).sig()
                    },
                    timeout,
                    r,
                ),
            ),
    {
        let sig = if self.past.stop {
            -1
        } else {
            self.past.sig
        };
        let r = self.s.wait(self.past.sock, sig, timeout);
        self.note(Ghost(wait_call(self.past.sock, sig, timeout, r)), sig == self.past.sig && r.0 > 0 && r.2 != 0);
        r
    }

    /// A datagram at the front of `buf`, its sender's address of `sa`, its control messages of `ctl`, when the results are
    /// lengths of them.
    pub fn recvmsg(&mut self, buf: &mut [u8; MAX_RECV], sa: &mut [u8; SA_MAX], ctl: &mut [u8; CTL_MAX]) -> (r: (
        i64,
        usize,
        usize,
    ))
        ensures
            final(self).same(old(self)),
            final(self).log() == old(self).log().push(recv_call(old(self).sock(), final(buf)@, final(sa)@, final(ctl)@, r)),
    {
        let r = self.s.recvmsg(self.past.sock, buf, sa, ctl);
        self.note(Ghost(recv_call(self.past.sock, buf@, sa@, ctl@, r)), false);
        r
    }

    /// **Every datagram is sent by a server on course** up to the end of its last turn, in the turn that followed it (`course::underway`). What
    /// this datagram is, the history of the turn says, at its end: carryover wr-turn-in-progress.
    pub fn send_underway(&mut self, d: &[u8], sa: &[u8; SA_MAX], sn: usize, ctl: &[u8; CTL_MAX], cn: usize) -> (r: i64)
        requires
            underway(old(self).began(), seen_by(old(self).log(), old(self).sig()), (most_sent() - 1) as nat),
        ensures
            final(self).same(old(self)),
            final(self).log() == old(self).log().push(
                Call::Send { fd: old(self).sock(), sa: front(sa@, sn as int), ctl: front(ctl@, cn as int), d: d@, r },
            ),
    {
        let r = self.s.sendmsg(self.past.sock, d, sa, sn, ctl, cn);
        self.note(Ghost(Call::Send { fd: self.past.sock, sa: front(sa@, sn as int), ctl: front(ctl@, cn as int), d: d@, r }), false);
        r
    }

    pub fn clock(&mut self) -> (r: (i64, i64))
        ensures
            final(self).same(old(self)),
            final(self).log() == old(self).log().push(Call::Clock { r }),
    {
        let r = self.s.clock();
        self.note(Ghost(Call::Clock { r }), false);
        r
    }

    pub fn getrandom(&mut self, buf: &mut [u8; RAND_CHUNK]) -> (r: i64)
        ensures
            final(self).same(old(self)),
            final(self).log() == old(self).log().push(
                if r == RAND_CHUNK {
                    Call::Random { got: final(buf)@ }
                } else {
                    Call::RandomErr { r }
                },
            ),
    {
        let r = self.s.getrandom(buf);
        self.note(
            Ghost(
                if r == RAND_CHUNK {
                    Call::Random { got: buf@ }
                } else {
                    Call::RandomErr { r }
                },
            ),
            false,
        );
        r
    }

    /// The process does not serve: its line to the operator, after which no call can be made. The whole log, the line last, is that
    /// of a process that did not serve (`not_served`), so the line is the one that names the refusal.
    pub fn refuse(self, d: &[u8]) -> (l: Ghost<Seq<Call>>)
        requires
            not_served(self.log().push(line_call(d@))),
        ensures
            l@ == self.log().push(line_call(d@)),
    {
        let Turns { mut s, past } = self;
        let _ = s.write(2, d);
        Ghost(past.log@.push(line_call(d@)))
    }

    /// Writes the line `d` and ends the process with exit code 1. The whole log, that line last, is that of a process cut off for a
    /// cause it shows (`cut_off`). Code 0 comes from `program`'s return alone, so it says `served`.
    pub fn stop_failed(&mut self, d: &[u8]) -> !
        requires
            cut_off(old(self).log().push(line_call(d@))),
    {
        let _ = self.s.write(2, d);
        self.s.exit(1)
    }
}

} // verus!
