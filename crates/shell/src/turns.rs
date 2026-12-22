//! The system calls a turn makes. `Turns` takes the `Sys` over from start-up's `Rec` (`Turns::begin`) and has no method
//! that opens, configures or binds anything: each is one call, on the server's socket where it takes one, and its record.
//! `Past`, the record, has the type invariant `Past::since`, so from start-up to the end of the process the calls are
//! start-up's and then turns' (`turned`), whatever generic code does with the `Io` over it.
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]  // spec fns: erased in a plain build
use crate::host::{lemma_turned_push, lemma_turned_refl, turn_call, turned};
use crate::host::Began;
use crate::sys::*;
use crate::theorem::MAX_RECV;

verus! {

/// Every call the process made, with the two descriptors start-up made.
pub struct Past {
    log: Ghost<Seq<Call>>,
    began: Ghost<Began>,
    sock: i32,
    sig: i32,
}

impl Past {
    #[verifier::type_invariant]
    closed spec fn since(self) -> bool {
        &&& self.began@.ok(self.sock, self.sig)
        &&& turned(self.began@.log(), self.log@, self.sock)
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
        Turns { s: h.into_sys(), past: Past { log: Ghost(l), began: Ghost(b), sock, sig } }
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
        let Past { log, began, sock, sig } = past;
        let ghost b = Began { loaded: true, ..began@ };
        assert(b.log() == began@.log());
        Turns { s, past: Past { log, began: Ghost(b), sock, sig } }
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

    fn note(&mut self, Ghost(c): Ghost<Call>)
        requires
            turn_call(c, old(self).sock()),
        ensures
            final(self).log() == old(self).log().push(c),
            final(self).same(old(self)),
    {
        proof {
            use_type_invariant(&self.past);
            lemma_turned_push(self.past.began@.log(), self.past.log@, self.past.sock, c);
        }
        self.past = Past {
            log: Ghost(self.past.log@.push(c)),
            began: Ghost(self.past.began@),
            sock: self.past.sock,
            sig: self.past.sig,
        };
    }

    /// Waits for the socket and, unless `quiet`, for the stop signals' descriptor.
    pub fn wait(&mut self, quiet: bool, timeout: Option<(i64, i64)>) -> (r: (i64, i16, i16))
        ensures
            final(self).same(old(self)),
            final(self).log() == old(self).log().push(
                Call::Wait {
                    fd: old(self).sock(),
                    sig: if quiet {
                        -1i32
                    } else {
                        old(self).sig()
                    },
                    timeout,
                    r,
                },
            ),
    {
        let sig = if quiet {
            -1
        } else {
            self.past.sig
        };
        let r = self.s.wait(self.past.sock, sig, timeout);
        self.note(Ghost(Call::Wait { fd: self.past.sock, sig, timeout, r }));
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
        self.note(Ghost(recv_call(self.past.sock, buf@, sa@, ctl@, r)));
        r
    }

    pub fn sendmsg(&mut self, d: &[u8], sa: &[u8; SA_MAX], sn: usize, ctl: &[u8; CTL_MAX], cn: usize) -> (r: i64)
        ensures
            final(self).same(old(self)),
            final(self).log() == old(self).log().push(
                Call::Send { fd: old(self).sock(), sa: front(sa@, sn as int), ctl: front(ctl@, cn as int), d: d@, r },
            ),
    {
        let r = self.s.sendmsg(self.past.sock, d, sa, sn, ctl, cn);
        self.note(Ghost(Call::Send { fd: self.past.sock, sa: front(sa@, sn as int), ctl: front(ctl@, cn as int), d: d@, r }));
        r
    }

    pub fn clock(&mut self) -> (r: (i64, i64))
        ensures
            final(self).same(old(self)),
            final(self).log() == old(self).log().push(Call::Clock { r }),
    {
        let r = self.s.clock();
        self.note(Ghost(Call::Clock { r }));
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
        );
        r
    }

    /// One line to the operator (standard error).
    pub fn write(&mut self, d: &[u8])
        ensures
            final(self).same(old(self)),
            final(self).log() == old(self).log().push(Call::Write { fd: 2, d: d@ }),
    {
        let _ = self.s.write(2, d);
        self.note(Ghost(Call::Write { fd: 2, d: d@ }));
    }

    /// Ends the process.
    pub fn exit(&mut self, code: i32) -> !
    {
        self.s.exit(code)
    }
}

} // verus!
