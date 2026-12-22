//! ct-front's `main`: `main_x` takes the arguments, reads the files its command line `F` (`Front`) names, hands
//! their bytes in that order to `F::run`, and writes, prints and exits as the `Outcome` says. `main_ok` states that
//! over the calls made and what each returned. `Ct` is ctmir's own command line (`crate::front`); ct-front runs
//! `ctasm::front::Asm`, which adds `asm=` to it.
//!
//! `Os` is the file-system and process boundary, the way `shell::io::Io` is the server's: no method has a requires or an
//! ensures, so any value the OS returns is consistent with it, and `Rec` records every call with its result. What is left
//! outside is `tools/ct-front`'s impl of `Os`, each method one std operation, and the exit with `main_x`'s code: that a
//! read's bytes are the file's and a write's bytes reach it is that forwarding, neither proved nor assumed here.
use crate::front::Outcome;
#[cfg(verus_keep_ghost)]
use crate::rel::views;
use crate::text::put;
use vstd::prelude::*;

verus! {

/// The calls ct-front makes of the OS. An `Err` holds the reason, for the message.
pub trait Os {
    /// The arguments, without the program's name.
    fn args(&mut self) -> (r: Vec<Vec<u8>>);

    /// The bytes of file `p`.
    fn read(&mut self, p: &Vec<u8>) -> (r: Result<Vec<u8>, Vec<u8>>);

    /// Makes `b` the bytes of file `p`.
    fn write(&mut self, p: &Vec<u8>, b: &Vec<u8>) -> (r: Result<(), Vec<u8>>);

    /// Prints `b` to stdout.
    fn out(&mut self, b: &Vec<u8>) -> (r: Result<(), Vec<u8>>);

    /// Prints `b` to stderr.
    fn err(&mut self, b: &Vec<u8>) -> (r: Result<(), Vec<u8>>);
}

/// A command line: which files a call reads, and what it does with their bytes.
pub trait Front {
    /// The files a call reads, in order.
    spec fn reads_spec(args: Seq<Seq<u8>>) -> Seq<Seq<u8>>;

    /// What outcome `o` means, `fs` the bytes of the files read.
    spec fn run_ok(args: Seq<Seq<u8>>, fs: Seq<Seq<u8>>, o: Outcome) -> bool;

    fn reads(args: &Vec<Vec<u8>>) -> (r: Vec<Vec<u8>>)
        ensures views(r@) == Self::reads_spec(views(args@));

    fn run(args: &Vec<Vec<u8>>, fs: Vec<Vec<u8>>) -> (o: Outcome)
        ensures Self::run_ok(views(args@), views(fs@), o);
}

/// `crate::front`'s command line.
pub struct Ct;

impl Front for Ct {
    open spec fn reads_spec(args: Seq<Seq<u8>>) -> Seq<Seq<u8>> { crate::front::reads_spec(args) }

    open spec fn run_ok(args: Seq<Seq<u8>>, fs: Seq<Seq<u8>>, o: Outcome) -> bool { crate::front::run_ok(args, fs, o) }

    fn reads(args: &Vec<Vec<u8>>) -> (r: Vec<Vec<u8>>) { crate::front::reads(args) }

    fn run(args: &Vec<Vec<u8>>, fs: Vec<Vec<u8>>) -> (o: Outcome) { crate::front::run(args, fs) }
}

/// One call after `args`, with its arguments.
pub ghost enum Call { Read(Seq<u8>), Write(Seq<u8>, Seq<u8>), Out(Seq<u8>), Err(Seq<u8>) }

/// A call and its result: a read's bytes (empty for the others), or the reason it failed.
pub ghost struct Ev { pub call: Call, pub res: Result<Seq<u8>, Seq<u8>> }

/// The result of a read.
pub open spec fn bytes(r: Result<Vec<u8>, Vec<u8>>) -> Result<Seq<u8>, Seq<u8>> {
    match r { Ok(b) => Ok(b@), Err(e) => Err(e@) }
}

/// The result of a call that returns no bytes.
pub open spec fn unit(r: Result<(), Vec<u8>>) -> Result<Seq<u8>, Seq<u8>> {
    match r { Ok(_) => Ok(seq![]), Err(e) => Err(e@) }
}

/// The calls of `l` are `cs`, in order, and none failed.
pub open spec fn done(l: Seq<Ev>, cs: Seq<Call>) -> bool {
    l.len() == cs.len() && forall|i: int| 0 <= i < l.len() ==> (#[trigger] l[i]).call == cs[i] && l[i].res is Ok
}

/// What a failure's message calls the file.
pub open spec fn name(c: Call) -> Seq<u8> {
    match c { Call::Read(p) => p, Call::Write(p, _) => p, Call::Out(_) => b"stdout"@, Call::Err(_) => b"stderr"@ }
}

/// The message for a failed call.
pub open spec fn msg(p: Seq<u8>, e: Seq<u8>) -> Seq<u8> { b"ct-front: "@ + p + b": "@ + e + b"\n"@ }

/// The calls of `l` are `cs` up to one that failed, then its message to stderr, and nothing after.
pub open spec fn stopped(l: Seq<Ev>, cs: Seq<Call>) -> bool {
    let k = l.len() - 2;
    &&& 0 <= k < cs.len()
    &&& done(l.take(k), cs.take(k))
    &&& l[k].call == cs[k]
    &&& l[k].res matches Err(e) && l[k + 1].call == Call::Err(msg(name(cs[k]), e))
}

pub open spec fn read_calls(ps: Seq<Seq<u8>>) -> Seq<Call> { ps.map_values(|p: Seq<u8>| Call::Read(p)) }

/// The bytes the reads of `l` returned, in order.
pub open spec fn got(l: Seq<Ev>) -> Seq<Seq<u8>> { l.map_values(|e: Ev| e.res->Ok_0) }

pub open spec fn write_calls(ws: Seq<(Vec<u8>, Vec<u8>)>) -> Seq<Call> {
    ws.map_values(|w: (Vec<u8>, Vec<u8>)| Call::Write(w.0@, w.1@))
}

/// What an outcome asks for: its files, then its two texts.
pub open spec fn out_calls(o: Outcome) -> Seq<Call> { write_calls(o.writes@) + seq![Call::Out(o.out@), Call::Err(o.err@)] }

/// The calls `l` and the exit code are what outcome `o` asks for, or stop at the first that fails, with code 1.
pub open spec fn carried(o: Outcome, l: Seq<Ev>, code: u8) -> bool {
    (done(l, out_calls(o)) && code == o.code) || (stopped(l, out_calls(o)) && code == 1)
}

/// **What a run of ct-front did**, `l` its calls in order and `code` its exit code. It read the files
/// `F::reads_spec(args)` names, in order, and nothing else; if one could not be read it wrote no file and exits 1. Otherwise
/// it carried out an outcome that is `F::run_ok` for the bytes those reads returned. So a code other than 1 means that every
/// call succeeded and that `F::run_ok` holds of the files read and written.
pub open spec fn main_ok<F: Front>(args: Seq<Seq<u8>>, l: Seq<Ev>, code: u8) -> bool {
    let rs = read_calls(F::reads_spec(args));
    let n = rs.len() as int;
    ||| stopped(l, rs) && code == 1
    ||| {
        &&& n <= l.len()
        &&& done(l.take(n), rs)
        &&& exists|o: Outcome| #[trigger] F::run_ok(args, got(l.take(n)), o) && carried(o, l.skip(n), code)
    }
}

/// The OS with the arguments it gave and every later call recorded. The fields are private: these methods make every call.
pub struct Rec<S: Os> { io: S, args: Vec<Vec<u8>>, log: Ghost<Seq<Ev>> }

impl<S: Os> Rec<S> {
    pub closed spec fn args(&self) -> Seq<Seq<u8>> { views(self.args@) }

    pub closed spec fn log(&self) -> Seq<Ev> { self.log@ }

    fn new(io: S) -> (r: Self)
        ensures r.log() == Seq::<Ev>::empty(),
    {
        let mut io = io;
        let args = io.args();
        Rec { io, args, log: Ghost(Seq::empty()) }
    }

    fn read(&mut self, p: &Vec<u8>) -> (r: Result<Vec<u8>, Vec<u8>>)
        ensures final(self).args == old(self).args,
            final(self).log() == old(self).log().push(Ev { call: Call::Read(p@), res: bytes(r) }),
    {
        let r = self.io.read(p);
        self.log = Ghost(self.log@.push(Ev { call: Call::Read(p@), res: bytes(r) }));
        r
    }

    fn write(&mut self, p: &Vec<u8>, b: &Vec<u8>) -> (r: Result<(), Vec<u8>>)
        ensures final(self).args == old(self).args,
            final(self).log() == old(self).log().push(Ev { call: Call::Write(p@, b@), res: unit(r) }),
    {
        let r = self.io.write(p, b);
        self.log = Ghost(self.log@.push(Ev { call: Call::Write(p@, b@), res: unit(r) }));
        r
    }

    fn out(&mut self, b: &Vec<u8>) -> (r: Result<(), Vec<u8>>)
        ensures final(self).args == old(self).args,
            final(self).log() == old(self).log().push(Ev { call: Call::Out(b@), res: unit(r) }),
    {
        let r = self.io.out(b);
        self.log = Ghost(self.log@.push(Ev { call: Call::Out(b@), res: unit(r) }));
        r
    }

    fn err(&mut self, b: &Vec<u8>) -> (r: Result<(), Vec<u8>>)
        ensures final(self).args == old(self).args,
            final(self).log() == old(self).log().push(Ev { call: Call::Err(b@), res: unit(r) }),
    {
        let r = self.io.err(b);
        self.log = Ghost(self.log@.push(Ev { call: Call::Err(b@), res: unit(r) }));
        r
    }

    /// The message of the call that just failed; the exit code is 1 whether or not it prints.
    fn die(&mut self, p: &[u8], e: Vec<u8>, Ghost(b): Ghost<int>, Ghost(cs): Ghost<Seq<Call>>)
        requires 0 <= b < old(self).log().len(), old(self).log().len() - b <= cs.len(),
            ({
                let l = old(self).log().skip(b);
                let k = l.len() - 1;
                &&& done(l.take(k), cs.take(k))
                &&& l[k].call == cs[k]
                &&& l[k].res == Err::<Seq<u8>, Seq<u8>>(e@)
                &&& name(cs[k]) == p@
            }),
        ensures final(self).args == old(self).args, final(self).log().take(b) == old(self).log().take(b),
            final(self).log().len() == old(self).log().len() + 1, stopped(final(self).log().skip(b), cs),
    {
        let ghost l0 = self.log();
        let mut t: Vec<u8> = Vec::new();
        put(&mut t, b"ct-front: ");
        put(&mut t, p);
        put(&mut t, b": ");
        put(&mut t, e.as_slice());
        put(&mut t, b"\n");
        proof { assert(t@ =~= msg(p@, e@)); }
        let _ = self.err(&t);
        proof {
            let l = self.log().skip(b);
            let k = l.len() - 2;
            assert(self.log().take(b) =~= l0.take(b));
            assert(l.take(k) =~= l0.skip(b).take(k));
            assert(l[k] == l0.skip(b)[k]);
        }
    }
}

/// One more call of `cs` succeeded.
proof fn lemma_step(l0: Seq<Ev>, e: Ev, b: int, cs: Seq<Call>)
    requires 0 <= b <= l0.len(), l0.len() - b < cs.len(), done(l0.skip(b), cs.take(l0.len() - b)), e.call == cs[l0.len() - b],
    ensures l0.push(e).take(b) == l0.take(b),
        l0.push(e).skip(b).take(l0.len() - b) == l0.skip(b),
        l0.push(e).skip(b)[l0.len() - b] == e,
        e.res is Ok ==> done(l0.push(e).skip(b), cs.take(l0.len() - b + 1)),
{
    let l = l0.push(e);
    assert(l.take(b) =~= l0.take(b));
    assert(l.skip(b).take(l0.len() - b) =~= l0.skip(b));
    if e.res is Ok {
        let (m, c) = (l.skip(b), cs.take(l0.len() - b + 1));
        assert forall|i: int| 0 <= i < m.len() implies (#[trigger] m[i]).call == c[i] && m[i].res is Ok by {
            if i < l0.len() - b { assert(m[i] == l0.skip(b)[i]); assert(c[i] == cs.take(l0.len() - b)[i]); }
        }
    }
}

/// Reads `ps` in order; `None`: one failed and its message is printed.
fn read_all<S: Os>(io: &mut Rec<S>, ps: &Vec<Vec<u8>>) -> (r: Option<Vec<Vec<u8>>>)
    requires old(io).log().len() == 0,
    ensures final(io).args == old(io).args,
        match r {
            Some(fs) => done(final(io).log(), read_calls(views(ps@))) && views(fs@) == got(final(io).log()),
            None => stopped(final(io).log(), read_calls(views(ps@))),
        },
{
    let ghost cs = read_calls(views(ps@));
    let mut fs: Vec<Vec<u8>> = Vec::new();
    let mut i: usize = 0;
    proof { assert(io.log().skip(0) =~= io.log()); }
    while i < ps.len()
        invariant i <= ps@.len(), cs == read_calls(views(ps@)), io.args == old(io).args, io.log().len() == i,
            done(io.log().skip(0), cs.take(i as int)), views(fs@) =~= got(io.log()),
        decreases ps.len() - i,
    {
        let ghost l0 = io.log();
        let ghost f0 = fs@;
        let r = io.read(&ps[i]);
        proof { assert(cs[i as int] == Call::Read(ps@[i as int]@)); lemma_step(l0, io.log().last(), 0, cs); }
        match r {
            Ok(b) => {
                fs.push(b);
                proof {
                    assert(views(fs@) =~= views(f0).push(b@));
                    assert(got(io.log()) =~= got(l0).push(b@));
                }
            },
            Err(e) => {
                io.die(ps[i].as_slice(), e, Ghost(0), Ghost(cs));
                proof { assert(io.log().skip(0) =~= io.log()); }
                return None;
            },
        }
        i += 1;
    }
    proof { assert(io.log().skip(0) =~= io.log()); assert(cs.take(i as int) =~= cs); }
    Some(fs)
}

/// Writes, prints and gives the exit code as `o` says.
fn carry<S: Os>(io: &mut Rec<S>, o: &Outcome) -> (code: u8)
    ensures final(io).args == old(io).args, final(io).log().len() >= old(io).log().len(),
        final(io).log().take(old(io).log().len() as int) == old(io).log(),
        carried(*o, final(io).log().skip(old(io).log().len() as int), code),
{
    let ghost cs = out_calls(*o);
    let ghost b = io.log().len() as int;
    let ghost n = o.writes@.len() as int;
    let mut i: usize = 0;
    proof { assert(io.log().take(b) =~= io.log()); }
    while i < o.writes.len()
        invariant i <= o.writes@.len(), n == o.writes@.len(), cs == out_calls(*o), io.args == old(io).args,
            b == old(io).log().len(), io.log().len() == b + i, io.log().take(b) == old(io).log(),
            done(io.log().skip(b), cs.take(i as int)),
        decreases o.writes.len() - i,
    {
        let ghost l0 = io.log();
        let w = &o.writes[i];
        let r = io.write(&w.0, &w.1);
        proof { assert(cs[i as int] == Call::Write(w.0@, w.1@)); lemma_step(l0, io.log().last(), b, cs); }
        if let Err(e) = r { io.die(w.0.as_slice(), e, Ghost(b), Ghost(cs)); return 1; }
        i += 1;
    }
    let ghost l0 = io.log();
    let r = io.out(&o.out);
    proof { assert(cs[n] == Call::Out(o.out@)); lemma_step(l0, io.log().last(), b, cs); }
    if let Err(e) = r { io.die(b"stdout", e, Ghost(b), Ghost(cs)); return 1; }
    let ghost l0 = io.log();
    let r = io.err(&o.err);
    proof { assert(cs[n + 1] == Call::Err(o.err@)); lemma_step(l0, io.log().last(), b, cs); }
    if let Err(e) = r { io.die(b"stderr", e, Ghost(b), Ghost(cs)); return 1; }
    proof { assert(cs.take(n + 2) =~= cs); }
    o.code
}

/// **ct-front**: the exit code, and the OS with the record of what was done.
pub fn main_x<F: Front, S: Os>(io: S) -> (r: (u8, Rec<S>))
    ensures main_ok::<F>(r.1.args(), r.1.log(), r.0),
{
    let mut io = Rec::new(io);
    let ps = F::reads(&io.args);
    let fs = match read_all(&mut io, &ps) {
        Some(fs) => fs,
        None => { return (1, io); },
    };
    let ghost l0 = io.log();
    let ghost f = views(fs@);
    let o = F::run(&io.args, fs);
    let code = carry(&mut io, &o);
    proof { assert(F::run_ok(io.args(), f, o) && carried(o, io.log().skip(l0.len() as int), code)); }
    (code, io)
}

} // verus!
