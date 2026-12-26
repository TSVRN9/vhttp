//! `names.rs` run on a file system in memory: every order of the file calls of two or three processes, and between any two of them a kill, a power cut or an error. No sampling: all states are visited.
//!
//! A process is the real code over `Script`, which answers from what the calls said so far and stops at the first new one; so its state is that list. What is checked in every state, and after a power cut in every
//! state: what has the database's name is whole, and has every commit that anybody was told of. And when all have ended or died, one process alone can open and compact it, or create it.
//!
//! What is believed of a system: a call happens at once; a lock goes with its last handle or its process; of the changes to a directory since its last flush a power cut keeps any, each whole.
use crate::names::{self, Draft, Fs, Number};
use std::cell::{Cell, RefCell};
use std::collections::{BTreeMap, HashSet};
use std::io::{self, ErrorKind};
use std::path::Path;
use std::rc::Rc;

/// 0: the database's name; 1: the temporary one.
type Name = u8;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Op {
    Stat(Name),
    Open(Name, bool),
    Dup(u8),
    Lock(u8),
    Links(u8),
    Zero(u8),
    Link(Name, Name),
    Rename(Name, Name),
    Unlink(Name),
    SyncDir,
    Close(u8),
    /// What is in the database of the open file.
    Read(u8),
    /// Makes the open file a whole database with these commits, or adds them; durable.
    Write(u8, u8),
    /// The client is told of these commits, which are in the open file.
    Tell(u8, u8),
}

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Res {
    Unit,
    Stat(Option<u8>),
    Handle(u8),
    Links(u8, u8),
    Bits(u8),
    Err(ErrorKind),
}

struct Script<'a> {
    said: &'a [(Op, Res)],
    at: Cell<usize>,
    next: RefCell<Option<Op>>,
}

impl Script<'_> {
    fn call(&self, op: Op) -> io::Result<Res> {
        if self.next.borrow().is_some() {
            return Err(ErrorKind::Interrupted.into());
        }
        match self.said.get(self.at.get()) {
            Some((was, r)) => {
                assert_eq!(*was, op, "a process that is not determined by what it was told");
                self.at.set(self.at.get() + 1);
                match r {
                    Res::Err(e) => Err((*e).into()),
                    r => Ok(*r),
                }
            },
            None => {
                *self.next.borrow_mut() = Some(op);
                Err(ErrorKind::Interrupted.into())
            },
        }
    }
}

struct Handle<'a>(u8, &'a Script<'a>);

impl Drop for Handle<'_> {
    fn drop(&mut self) {
        let _ = self.1.call(Op::Close(self.0));
    }
}

fn name(p: &Path) -> Name {
    match p.to_str().unwrap() {
        "db" => 0,
        "db-unfinished" => 1,
        // of another draft's draft there is none
        _ => panic!(),
    }
}

impl<'a> Fs for &'a Script<'a> {
    type H = Handle<'a>;

    fn stat(&self, p: &Path) -> io::Result<Option<(Number, bool)>> {
        let Res::Stat(n) = self.call(Op::Stat(name(p)))? else { panic!() };
        Ok(n.map(|n| ((0, n as u64), true)))
    }
    fn opens(&self, p: &Path) -> io::Result<Option<(Number, bool)>> {
        self.stat(p)
    }
    fn open(&self, p: &Path, create: bool) -> io::Result<Handle<'a>> {
        let Res::Handle(h) = self.call(Op::Open(name(p), create))? else { panic!() };
        Ok(Handle(h, self))
    }
    fn dup(&self, h: &Handle<'a>) -> io::Result<Handle<'a>> {
        let Res::Handle(h) = self.call(Op::Dup(h.0))? else { panic!() };
        Ok(Handle(h, self))
    }
    fn lock(&self, h: &Handle<'a>) -> io::Result<()> {
        self.call(Op::Lock(h.0)).map(drop)
    }
    fn links(&self, h: &Handle<'a>) -> io::Result<(Number, u64)> {
        let Res::Links(n, k) = self.call(Op::Links(h.0))? else { panic!() };
        Ok(((0, n as u64), k as u64))
    }
    fn zero(&self, h: &Handle<'a>, _: u64) -> io::Result<()> {
        self.call(Op::Zero(h.0)).map(drop)
    }
    fn link(&self, a: &Path, b: &Path) -> io::Result<()> {
        self.call(Op::Link(name(a), name(b))).map(drop)
    }
    fn rename(&self, a: &Path, b: &Path) -> io::Result<()> {
        self.call(Op::Rename(name(a), name(b))).map(drop)
    }
    fn unlink(&self, a: &Path) -> io::Result<()> {
        self.call(Op::Unlink(name(a))).map(drop)
    }
    fn sync_dir(&self, _: &Path) -> io::Result<()> {
        self.call(Op::SyncDir).map(drop)
    }
}

/// What a process does; the number is its commit.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Prog {
    /// `SqlFile::create`, and a commit.
    Create(u8),
    /// `SqlFile::open`, and a commit.
    Open(u8),
    /// `db_cli::backup::compact`.
    Compact,
    /// `SqlFile::compact` of an open database, and a commit into the file that it goes on with.
    InUse(u8),
}

/// `Place` of `db_guard::file`: the file, and the one that may have taken its place.
struct At<'a> {
    file: Handle<'a>,
    new: Option<Handle<'a>>,
}

impl<'a> At<'a> {
    fn settle(&mut self, fs: &'a Script<'a>, db: &Path) -> io::Result<()> {
        if let Some(new) = &self.new {
            if names::settle(&fs, new, db)? {
                self.file = self.new.take().unwrap();
            }
            self.new = None;
        }
        Ok(())
    }

    fn compact(&mut self, fs: &'a Script<'a>, db: &Path) -> io::Result<()> {
        self.settle(fs, db)?;
        if !names::settle(&fs, &self.file, db)? {
            return Err(names::moved());
        }
        let Res::Bits(b) = fs.call(Op::Read(self.file.0))? else { panic!() };
        let (draft, new) = Draft::new(fs, db, 1)?;
        fs.call(Op::Write(new.0, b))?;
        let r = draft.replace(&self.file);
        if r.is_ok() { self.file = new } else { self.new = Some(new) }
        r
    }
}

fn run<'a>(p: Prog, fs: &'a Script<'a>) -> io::Result<()> {
    let db = Path::new("db");
    let commit = |h: &Handle, n: u8| {
        fs.call(Op::Write(h.0, 1 << n))?;
        fs.call(Op::Tell(h.0, 1 << n)).map(drop)
    };
    match p {
        Prog::Create(n) => {
            if fs.stat(db)?.is_some() {
                return Err(ErrorKind::AlreadyExists.into());
            }
            let (draft, h) = Draft::new(fs, db, 1)?;
            fs.call(Op::Write(h.0, 0))?;
            draft.publish()?;
            commit(&h, n)
        },
        Prog::Open(n) => {
            let h = names::open(&fs, db)?;
            names::tidy(&fs, &h, db)?;
            commit(&h, n)
        },
        Prog::Compact => {
            let h = names::open(&fs, db)?;
            names::tidy(&fs, &h, db)?;
            let Res::Bits(b) = fs.call(Op::Read(h.0))? else { panic!() };
            let (draft, new) = Draft::new(fs, db, 1)?;
            fs.call(Op::Write(new.0, b))?;
            draft.replace(&h)
        },
        Prog::InUse(n) => {
            let h = names::open(&fs, db)?;
            names::tidy(&fs, &h, db)?;
            let mut at = At { file: h, new: None };
            // as `Home::remake` in db-guard; when it fails, the client may ask for the same again
            if at.compact(fs, db).is_err() {
                let _ = at.compact(fs, db);
            }
            // and then `SqlFile::again`
            if at.settle(fs, db).is_err() {
                at.settle(fs, db)?;
            }
            commit(&at.file, n)
        },
    }
}

#[derive(Clone, PartialEq, Eq, Hash)]
struct Proc {
    prog: Prog,
    said: Vec<(Op, Res)>,
    dead: bool,
    /// For each handle the opening it belongs to.
    handles: Vec<Option<u8>>,
}

/// An opening of a file, which has the lock or not.
#[derive(Clone, PartialEq, Eq, Hash)]
struct Opening {
    file: u8,
    handles: u8,
}

#[derive(Clone, PartialEq, Eq, Hash)]
struct State {
    names: BTreeMap<Name, u8>,
    /// The names on the drive, and what was done since.
    drive: BTreeMap<Name, u8>,
    since: Vec<Dir>,
    /// `None`: no whole database.
    files: Vec<(Option<u8>, Option<u8>)>,
    openings: Vec<Opening>,
    procs: Vec<Proc>,
    told: u8,
    errors: u8,
    /// Somebody who knows no rules may take the database away, once: it is this file then.
    away: bool,
    gone: Option<u8>,
}

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
enum Dir {
    Set(Name, u8),
    Unset(Name),
    Move(Name, Name, u8),
}

fn apply(names: &mut BTreeMap<Name, u8>, d: Dir) {
    match d {
        Dir::Set(n, f) => { names.insert(n, f); },
        Dir::Unset(n) => { names.remove(&n); },
        Dir::Move(a, b, f) => {
            names.remove(&a);
            names.insert(b, f);
        },
    }
}

/// The next call of the process, or how it ended.
fn next(p: &Proc) -> Result<Op, io::Result<()>> {
    let s = Script { said: &p.said, at: Cell::new(0), next: RefCell::new(None) };
    let r = run(p.prog, &s);
    let op = *s.next.borrow();
    op.ok_or(r)
}

impl State {
    fn new(progs: &[Prog], names: &[(Name, u8)], files: &[Option<u8>]) -> State {
        let names: BTreeMap<_, _> = names.iter().copied().collect();
        let told = names.get(&0).map_or(0, |f| files[*f as usize].unwrap());
        State {
            drive: names.clone(),
            names,
            since: vec![],
            files: files.iter().map(|f| (*f, None)).collect(),
            openings: vec![],
            procs: progs.iter().map(|p| Proc { prog: *p, said: vec![], dead: false, handles: vec![] }).collect(),
            told,
            errors: 0,
            away: false,
            gone: None,
        }
    }

    fn dir(&mut self, d: Dir) {
        apply(&mut self.names, d);
        self.since.push(d);
    }

    fn handle(&mut self, p: usize, o: u8) -> Res {
        self.openings[o as usize].handles += 1;
        self.procs[p].handles.push(Some(o));
        Res::Handle(self.procs[p].handles.len() as u8 - 1)
    }

    fn close(&mut self, p: usize, h: u8) {
        if let Some(o) = self.procs[p].handles[h as usize].take() {
            let x = &mut self.openings[o as usize];
            x.handles -= 1;
            let f = &mut self.files[x.file as usize];
            if x.handles == 0 && f.1 == Some(o) {
                f.1 = None;
            }
        }
    }

    fn call(&mut self, p: usize, op: Op) -> Res {
        let opening = |s: &Self, h: u8| s.procs[p].handles[h as usize].unwrap();
        let file = |s: &Self, h: u8| s.openings[opening(s, h) as usize].file as usize;
        match op {
            Op::Stat(n) => Res::Stat(self.names.get(&n).copied()),
            Op::Open(n, create) => {
                let f = match self.names.get(&n) {
                    Some(f) => *f,
                    None if !create => return Res::Err(ErrorKind::NotFound),
                    None => {
                        self.files.push((None, None));
                        let f = self.files.len() as u8 - 1;
                        self.dir(Dir::Set(n, f));
                        f
                    },
                };
                self.openings.push(Opening { file: f, handles: 0 });
                self.handle(p, self.openings.len() as u8 - 1)
            },
            Op::Dup(h) => self.handle(p, opening(self, h)),
            Op::Lock(h) => {
                let o = opening(self, h);
                let f = file(self, h);
                match self.files[f].1 {
                    Some(q) if q != o => Res::Err(ErrorKind::WouldBlock),
                    _ => {
                        self.files[f].1 = Some(o);
                        Res::Unit
                    },
                }
            },
            Op::Links(h) => {
                let f = file(self, h) as u8;
                Res::Links(f, self.names.values().filter(|x| **x == f).count() as u8)
            },
            Op::Zero(h) => {
                let f = file(self, h);
                self.files[f].0 = None;
                Res::Unit
            },
            Op::Link(a, b) => match (self.names.get(&a).copied(), self.names.contains_key(&b)) {
                (None, _) => Res::Err(ErrorKind::NotFound),
                (_, true) => Res::Err(ErrorKind::AlreadyExists),
                (Some(f), _) => {
                    self.dir(Dir::Set(b, f));
                    Res::Unit
                },
            },
            Op::Rename(a, b) => match self.names.get(&a).copied() {
                None => Res::Err(ErrorKind::NotFound),
                Some(f) => {
                    self.dir(Dir::Move(a, b, f));
                    Res::Unit
                },
            },
            Op::Unlink(a) => {
                if !self.names.contains_key(&a) {
                    return Res::Err(ErrorKind::NotFound);
                }
                self.dir(Dir::Unset(a));
                Res::Unit
            },
            Op::SyncDir => {
                self.drive = self.names.clone();
                self.since.clear();
                Res::Unit
            },
            Op::Close(h) => {
                self.close(p, h);
                Res::Unit
            },
            Op::Read(h) => Res::Bits(self.files[file(self, h)].0.expect("a database that is not whole was opened")),
            Op::Write(h, bits) => {
                let f = file(self, h);
                self.files[f].0 = Some(self.files[f].0.unwrap_or(0) | bits);
                Res::Unit
            },
            Op::Tell(h, bits) => {
                // what somebody took away is theirs
                if self.gone != Some(file(self, h) as u8) {
                    self.told |= bits;
                }
                Res::Unit
            },
        }
    }

    fn step(&self, p: usize, op: Op, fail: bool) -> State {
        let mut s = self.clone();
        let r = if fail {
            s.errors += 1;
            Res::Err(ErrorKind::Other)
        } else {
            s.call(p, op)
        };
        s.procs[p].said.push((op, r));
        s
    }

    fn kill(&self, p: usize) -> State {
        let mut s = self.clone();
        s.procs[p].dead = true;
        for h in 0..s.procs[p].handles.len() {
            s.close(p, h as u8);
        }
        s
    }

    /// Every state that a power cut may leave.
    fn cuts(&self) -> Vec<State> {
        (0..1u32 << self.since.len()).map(|keep| {
            let mut s = self.clone();
            s.names = s.drive.clone();
            for (i, d) in self.since.iter().enumerate() {
                if keep >> i & 1 == 1 {
                    apply(&mut s.names, *d);
                }
            }
            s.drive = s.names.clone();
            s.since.clear();
            s.openings.clear();
            s.procs.clear();
            for f in &mut s.files {
                f.1 = None;
            }
            s
        }).collect()
    }

    fn check(&self) -> Result<(), String> {
        match self.names.get(&0).map(|f| self.files[*f as usize].0) {
            None if self.told != 0 => Err(format!("commits {:b} were told, and there is no database", self.told)),
            Some(None) => Err("what has the name is not whole".into()),
            Some(Some(b)) if self.told & !b != 0 => Err(format!("commits {:b} were told, {b:b} are there", self.told)),
            _ => Ok(()),
        }
    }

    /// Nobody else runs: `p` must do what it is for.
    fn alone(&self, p: Prog) -> Result<State, String> {
        let mut s = self.clone();
        s.procs = vec![Proc { prog: p, said: vec![], dead: false, handles: vec![] }];
        loop {
            match next(&s.procs[0]) {
                Ok(op) => s = s.step(0, op, false),
                Err(Ok(())) => return s.check().map(|()| s),
                Err(Err(e)) => return Err(format!("{p:?} alone afterwards: {e}")),
            }
            s.check()?;
        }
    }

    fn after(&self) -> Result<(), String> {
        let s = if self.names.contains_key(&0) { self.clone() } else { self.alone(Prog::Create(6))? };
        let s = s.alone(Prog::Open(7))?;
        s.alone(Prog::Compact).map(drop)
    }

    /// The same state in the form that all equal ones have: who has ended or died is out, what nobody can reach is empty, and openings are in the order of their handles.
    fn plain(mut self) -> State {
        for p in &mut self.procs {
            if p.dead || next(p).is_err() {
                p.dead = true;
                p.said.clear();
            }
        }
        // what a process that ended had open is closed
        for p in 0..self.procs.len() {
            if self.procs[p].dead {
                for h in 0..self.procs[p].handles.len() {
                    self.close(p, h as u8);
                }
                self.procs[p].handles.clear();
            }
        }
        let old = std::mem::take(&mut self.openings);
        let mut to = vec![None; old.len()];
        for h in self.procs.iter_mut().flat_map(|p| &mut p.handles) {
            if let Some(o) = h {
                let n = *to[*o as usize].get_or_insert_with(|| {
                    self.openings.push(old[*o as usize].clone());
                    self.openings.len() as u8 - 1
                });
                *h = Some(n);
            }
        }
        let used = |f: u8, s: &State| s.names.values().chain(s.drive.values()).any(|x| *x == f) || s.openings.iter().any(|x| x.file == f)
            || s.since.iter().any(|d| matches!(d, Dir::Set(_, x) | Dir::Move(_, _, x) if *x == f));
        for f in 0..self.files.len() {
            self.files[f].1 = self.files[f].1.and_then(|o| to[o as usize]);
            if !used(f as u8, &self) {
                self.files[f] = (None, None);
                if self.gone == Some(f as u8) {
                    self.gone = None;
                }
            }
        }
        self
    }
}

/// How a state came about: the last event, and the one before.
struct Past(String, Option<Rc<Past>>);

fn story(mut p: Option<&Rc<Past>>) -> String {
    let mut l = vec![];
    while let Some(x) = p {
        l.push(x.0.as_str());
        p = x.1.as_ref();
    }
    l.reverse();
    l.join("\n")
}

/// Visits all states. The first that is wrong, and how it came about.
fn explore(start: State, errors: u8) -> Result<usize, String> {
    let mut seen = HashSet::from([start.clone()]);
    let mut left = HashSet::new();
    let mut todo: Vec<(State, Option<Rc<Past>>)> = vec![(start, None)];
    while let Some((s, past)) = todo.pop() {
        let wrong = |e: String| format!("{e}\n{}", story(past.as_ref()));
        s.check().map_err(wrong)?;
        for c in s.cuts() {
            if left.insert(c.clone()) {
                c.check().and_then(|()| c.after()).map_err(|e| wrong(format!("after a power cut: {e}")))?;
            }
        }
        let mut go = vec![];
        if let (true, Some(f)) = (s.away, s.names.get(&0)) {
            let mut n = s.clone();
            n.gone = Some(*f);
            n.away = false;
            n.told = 0;
            n.dir(Dir::Unset(0));
            go.push(("the database is taken away".into(), n));
        }
        let ops: Vec<_> = (0..s.procs.len()).filter(|p| !s.procs[*p].dead).filter_map(|p| next(&s.procs[p]).ok().map(|op| (p, op))).collect();
        if ops.is_empty() {
            s.after().map_err(wrong)?;
        }
        // nobody else sees a `Dup`, so it need not take its turn among the others' calls
        let quiet = ops.iter().find(|x| matches!(x.1, Op::Dup(_))).copied();
        for (p, op) in quiet.map_or(ops, |x| vec![x]) {
            let who = format!("{p} {:?}", s.procs[p].prog);
            let n = s.step(p, op, false);
            go.push((format!("{who}: {op:?} = {:?}", n.procs[p].said.last().unwrap().1), n));
            go.push((format!("{who} is killed"), s.kill(p)));
            if s.errors < errors && !matches!(op, Op::Close(_) | Op::Tell(..)) {
                go.push((format!("{who}: {op:?} fails"), s.step(p, op, true)));
            }
        }
        for (what, n) in go {
            let n = n.plain();
            if seen.insert(n.clone()) {
                todo.push((n, Some(Rc::new(Past(what, past.clone())))));
            }
        }
    }
    Ok(seen.len())
}

/// Nothing there; a creation cut short; a database; the same with a leftover; `publish` cut short.
fn starts(progs: &[Prog]) -> Vec<State> {
    vec![
        State::new(progs, &[], &[]),
        State::new(progs, &[(1, 0)], &[None]),
        State::new(progs, &[(0, 0)], &[Some(32)]),
        State::new(progs, &[(0, 0), (1, 1)], &[Some(32), Some(0)]),
        State::new(progs, &[(0, 0), (1, 0)], &[Some(32)]),
    ]
}

fn all(sets: &[&[Prog]], errors: u8, away: bool) {
    for progs in sets {
        for (i, mut s) in starts(progs).into_iter().enumerate() {
            s.away = away;
            match explore(s, errors) {
                Ok(n) => println!("{progs:?} from {i}: {n} states"),
                Err(e) => panic!("{progs:?} from {i}: {e}"),
            }
        }
    }
}

use Prog::*;

#[test]
fn one_and_two_processes_and_an_error() {
    all(&[&[Create(0)], &[Open(0)], &[Compact], &[Create(0), Create(1)], &[Create(0), Open(1)], &[Create(0), Compact], &[Open(0), Compact], &[Compact, Compact]], 1, false);
    all(&[&[InUse(0), Create(1)], &[InUse(0), Open(1)], &[InUse(0), Compact], &[InUse(0), InUse(1)]], 1, false);
}

/// The rename, the flush after it and the first question may each fail.
#[test]
fn a_compaction_in_use_and_errors() {
    all(&[&[InUse(0)]], 4, false);
}

/// Not with `Compact`: between its last look and the rename it can take the name from a database that was put there just then (`Draft::replace`).
#[test]
fn two_and_somebody_who_deletes() {
    all(&[&[Create(0), Create(1)], &[Create(0), Open(1)], &[Open(0), Open(1)]], 1, true);
}

/// A minute or so, in a release build.
#[test]
#[ignore]
fn three_and_somebody_who_deletes() {
    all(&[&[Create(0), Create(1), Create(2)]], 0, true);
}

/// Minutes, in a release build.
#[test]
#[ignore]
fn three_processes() {
    all(&[&[Create(0), Open(1), Compact], &[Create(0), Create(1), Open(2)], &[Create(0), Create(1), Create(2)], &[Open(0), Compact, Compact], &[InUse(0), Open(1), Compact], &[InUse(0), Create(1), Open(2)]], 0, false);
}
