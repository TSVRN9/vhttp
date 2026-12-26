//! `db-stress [FIRST_SEED [SEEDS [STEPS]]]`: random SQL on several connections through the shell, on a device that loses power, against
//! SQLite. `db-stress --show SEED STEPS` prints one run. Every difference is printed; the status is 1 if there was one.
//! `db-stress --lies [FIRST_SEED [SEEDS [STEPS]]]` is the same on a device that is worse than docs/db/TRUSTED.md takes it to be: it loses one write of the
//! log, or any number of the others, and does not say so; and now and then a copy with blocks from a while ago is opened. Then an answer
//! may be an error, but never a wrong one, and what opens is the last state.
//! Four seeds in eight have a database of one flush a commit. Its log says nothing of a last write that was lost, so with `--lies` only its other writes are.
//!
//! What is compared: every answer, rows in order, with SQLite's on the state the transaction began from; the same again when it
//! commits, on the state all commits before it lead to (so the run is serializable in commit order); when a commit is refused; and after
//! each power cut every table, which must be what was committed, with or without the one commit that was under way.
#![forbid(unsafe_code)]
use db_cli::random::{chained, table_name, Gen, Profile, Stmt, TABLES};
use db_cli::shell::{first, show, why, Mode, Shell};
use db_cli::files::Flushes;
use db_cli::sim::{Lie, Sim};
use db_cli::sqlite::{Cel, Error, Got, Sqlite, NOT_NULL, UNIQUE};
use db_query::exec::Out;
use db_query::sem::SqlErr;
use db_query::val::Val;
use dbkv::session::{Fail, Sql};
use dbspec::seams::DbError;
use std::collections::BTreeMap;

const LOG: u64 = 300;
const BLOCKS: usize = 6000;
/// On a device that lies the log is short, so that most pages are read from the file: only there can one be old.
const SHORT: u64 = 80;

/// An answer in a form both can have. Errors are classes: which of a row's faults is named first is not compared.
#[derive(Clone, PartialEq, Debug)]
enum Answer {
    Rows(String),
    Count(u64),
    /// CREATE, DROP.
    Done,
    Constraint,
    /// The name is there already, or is not.
    Exists,
    Missing,
    /// Ours only: overflow, division by zero.
    Overflow,
    Divided,
    Other(String),
}

fn text(rows: Vec<Vec<u8>>) -> String {
    String::from_utf8(rows.concat()).expect("texts are UTF-8")
}

fn of_ours(r: &Result<Out, Fail>) -> Answer {
    match r {
        Ok(Out::Done) => Answer::Done,
        Ok(Out::Count(n)) => Answer::Count(*n),
        Ok(out) => {
            let mut v = Vec::new();
            show(&mut v, Mode::Quote, out).expect("a vector takes all");
            Answer::Rows(text(vec![v]))
        }
        Err(Fail::Sql(e)) => match e {
            SqlErr::NotNull | SqlErr::Unique => Answer::Constraint,
            SqlErr::TableExists | SqlErr::IndexExists => Answer::Exists,
            SqlErr::NoSuchTable | SqlErr::NoSuchIndex => Answer::Missing,
            SqlErr::OutOfRange => Answer::Overflow,
            SqlErr::DivisionByZero => Answer::Divided,
            _ => Answer::Other(why(&Fail::Sql(*e))),
        },
        Err(e) => Answer::Other(why(e)),
    }
}

/// SQLite's answer; where ours has a boolean, its 0 or 1 is one.
fn of_lite(r: Result<Got, Error>, ours: &Result<Out, Fail>, sql: &str) -> Answer {
    match r {
        Ok(Got::Rows(rows)) => {
            let kinds = match ours {
                Ok(Out::Rows(_, r)) => r.as_slice(),
                _ => &[],
            };
            let is_bool = |i: usize, j: usize| kinds.get(i).and_then(|r| r.get(j)).is_some_and(|v| matches!(v, Val::Bool(_)));
            let line = |(i, r): (usize, Vec<Cel>)| {
                let cells: Vec<Vec<u8>> = r
                    .iter()
                    .enumerate()
                    .map(|(j, c)| match c {
                        Cel::Int(n @ 0..=1) if is_bool(i, j) => if *n == 1 { "TRUE" } else { "FALSE" }.into(),
                        c => c.literal(),
                    })
                    .collect();
                [cells.join(&b","[..]), b"\n".to_vec()].concat()
            };
            Answer::Rows(text(rows.into_iter().enumerate().map(line).collect()))
        }
        Ok(Got::Count(_)) if sql.starts_with("CREATE") || sql.starts_with("DROP") => Answer::Done,
        Ok(Got::Count(n)) => Answer::Count(n),
        Err(Error(c, _)) if UNIQUE.contains(&c) || c == NOT_NULL => Answer::Constraint,
        Err(Error(_, m)) if m.contains("already exists") => Answer::Exists,
        Err(Error(_, m)) if m.contains("no such table") || m.contains("no such index") => Answer::Missing,
        Err(Error(_, m)) if m.contains("integer overflow") => Answer::Overflow,
        Err(e) => Answer::Other(format!("{e:?}")),
    }
}

/// Whether four numbers of the tables, or a few with those of a statement, can have a product outside 64 bits.
fn has_large(db: &Sqlite) -> bool {
    [("a", "t0"), ("b", "t0"), ("a", "t1"), ("c", "t1"), ("v", "t2"), ("q", "t3")].iter().any(|(c, t)| {
        let r = db.run(&format!("SELECT 1 FROM {t} WHERE {c} NOT BETWEEN -10000 AND 10000 LIMIT 1"));
        matches!(r, Ok(Got::Rows(r)) if !r.is_empty())
    })
}

/// Runs `s` on `db`, inside a transaction, and keeps its effect only if ours had one. `Err`: the answers differ.
fn compare(db: &Sqlite, s: &Stmt, ours: &Result<Out, Fail>, big: bool, tally: &mut BTreeMap<String, u64>) -> Result<(), String> {
    let must = |sql: &str| db.run(sql).map_err(|e| format!("SQLite: {sql}: {e:?}"));
    must("SAVEPOINT s")?;
    let mut lite = None;
    for (i, sql) in s.lite.iter().enumerate() {
        let r = db.run(sql);
        let failed = r.is_err();
        if i == s.answer || failed {
            lite = Some(of_lite(r, ours, sql));
        }
        if failed {
            break;
        }
    }
    let (mut o, mut l) = (of_ours(ours), lite.expect("one of them answers"));
    if s.garbled {
        // SQLite takes more than we do; what we take must mean the same, but nothing fixes its order
        if matches!(ours, Err(Fail::Sql(_))) {
            *tally.entry("garbled, refused".into()).or_default() += 1;
            must("ROLLBACK TO s")?;
            return must("RELEASE s").map(|_| ());
        }
        *tally.entry("garbled, but a statement".into()).or_default() += 1;
        let cut = s.ours.contains("LIMIT");
        // F2: SQLite, as the standard once did, takes a bare number for the number of a column
        let by = s.ours.split("ORDER BY").nth(1).unwrap_or("").split("LIMIT").next().unwrap_or("");
        if by.split(',').any(|t| t.split(['(', ')', ' ', '-']).find(|w| !w.is_empty()).is_some_and(|w| w.parse::<u64>().is_ok())) {
            *tally.entry("ORDER BY a number (F2)".into()).or_default() += 1;
            return must("RELEASE s").map(|_| ());
        }
        if o != l && chained(&s.ours) {
            *tally.entry("chained comparisons (F3)".into()).or_default() += 1;
            return must("RELEASE s").map(|_| ());
        }
        // F4: a name in ON is looked for in the tables joined so far, as the standard has it; SQLite looks in those joined later, too
        let later = matches!(&l, Answer::Other(e) if e.contains("ambiguous column name"));
        if later && matches!(o, Answer::Rows(_)) && s.ours.matches("JOIN").count() > 1 {
            *tally.entry("ON before a later table (F4)".into()).or_default() += 1;
            return must("RELEASE s").map(|_| ());
        }
        for a in [&mut o, &mut l] {
            if let Answer::Rows(r) = a {
                // which of SQLite's numbers are booleans was told by the place of the row
                *r = r.replace("TRUE", "1").replace("FALSE", "0");
                let mut lines: Vec<&str> = r.split('\n').collect();
                lines.sort_unstable();
                // and with a LIMIT not even which rows
                *r = if cut { String::new() } else { lines.join("\n") };
            }
        }
    }
    if ours.is_err() {
        must("ROLLBACK TO s")?;
    }
    must("RELEASE s")?;
    // where the semantics have an error and SQLite goes on with NULL or a REAL; and SQLite's SUM fails if a partial sum does not fit,
    // ours only if the total does not. That there was an overflow is not checked beyond that there could be one.
    let by_design = match (&o, &l) {
        (Answer::Overflow, _) | (Answer::Rows(_), Answer::Overflow) => o == l || big || has_large(db),
        (Answer::Divided, _) => s.divides,
        _ => false,
    };
    let kind = match &o {
        Answer::Rows(r) if r.is_empty() => "no rows",
        Answer::Rows(_) => "rows",
        Answer::Count(0) => "changed nothing",
        Answer::Count(_) => "changed rows",
        Answer::Done => "tables and indexes",
        Answer::Constraint => "constraint",
        Answer::Exists | Answer::Missing => "names",
        Answer::Overflow | Answer::Divided => "stricter by design",
        Answer::Other(_) => "other",
    };
    *tally.entry(kind.into()).or_default() += 1;
    if o == l || by_design { Ok(()) } else { Err(format!("ours:   {o:?}\nSQLite: {l:?}")) }
}

/// One statement a transaction ran and its answer.
type Said = (Stmt, Result<Out, Fail>);

enum State {
    Idle,
    Open {
        at: Sqlite,
        said: Vec<Said>,
        wrote: bool,
        since: u64,
    },
    /// After an error of the store.
    Failed,
}

struct Run {
    gen: Gen,
    dev: Sim,
    sh: Option<Shell<Sim>>,
    conns: Vec<State>,
    /// What was committed.
    main: Sqlite,
    /// Commits that wrote.
    commits: u64,
    tally: BTreeMap<String, u64>,
    loud: bool,
    /// The store has said `Read` or `Corrupt`.
    unread: bool,
    /// The device lies.
    lies: bool,
    flushes: Flushes,
    /// Blocks of the header and the logs.
    front: usize,
    /// It was found out, and the run is over.
    over: bool,
}

fn wrote(r: &Result<Out, Fail>) -> bool {
    matches!(r, Ok(Out::Done)) || matches!(r, Ok(Out::Count(n)) if *n > 0)
}

const CONNS: usize = 3;

impl Run {
    fn new(seed: u64, loud: bool, lies: bool) -> Run {
        let log = if lies { SHORT } else { LOG };
        let profile = Profile { big: seed % 4 == 1, long: seed % 4 == 2 };
        let dev = Sim::new(BLOCKS, seed);
        let flushes = if seed / 4 % 2 == 1 { Flushes::One } else { Flushes::Two };
        let db = Sql::create_as(dev.clone(), log, flushes).unwrap_or_else(|e| panic!("create: {e:?}"));
        dev.set_bad_reads((seed % 4 == 3).then_some(300));
        let mut r = Run {
            gen: Gen::new(seed, profile),
            dev,
            sh: Some(Shell::new(db)),
            conns: Vec::new(),
            main: Sqlite::open(":memory:"),
            commits: 0,
            tally: BTreeMap::new(),
            loud,
            unread: false,
            lies,
            flushes,
            front: 1 + dbpager::vol::parts(log) as usize,
            over: false,
        };
        r.reset();
        r
    }

    fn reset(&mut self) {
        self.conns = (0..CONNS).map(|_| State::Idle).collect();
    }

    fn count(&mut self, what: &str) {
        *self.tally.entry(what.into()).or_default() += 1;
    }

    /// Runs a text on connection `c` as the shell does with what is typed.
    fn ask(&mut self, c: usize, sql: &str) -> Result<Out, Fail> {
        let typed = self.gen.dress(sql);
        let sh = self.sh.as_mut().expect("open");
        sh.switch(c as u64);
        let (s, rest) = first(typed.as_bytes()).expect("one statement");
        assert!(rest.is_empty(), "the shell splits {typed:?}");
        let r = sh.run(s);
        self.unread |= matches!(r, Err(Fail::Store(DbError::Read(_) | DbError::Corrupt(_))));
        if self.loud {
            println!("{c}> {sql}\n   {:?}", of_ours(&r));
        }
        r
    }

    /// An error of the store that the device explains.
    fn excused(&self, r: &Result<Out, Fail>) -> bool {
        // a key of the tree has at most 511 bytes, and a text already in a table can become one
        self.gen.profile.long && matches!(r, Err(Fail::Store(DbError::TooBig)))
    }

    /// A write was lost: any error may come of it.
    fn hurt(&self) -> bool {
        self.lies && self.dev.lost() > 0
    }

    /// The end of a run on a device that was found out. What is there now is refused, or it is the last state, or that with `doubt`.
    fn caught(&mut self, doubt: Vec<Stmt>) -> Result<(), String> {
        self.over = true;
        self.count("lost writes found out");
        self.reset();
        self.sh = None;
        if doubt.is_empty() {
            return self.opens(self.dev.fork(true, 1), &[]);
        }
        let with = Sqlite::open(":memory:");
        with.copy_from(&self.main);
        _ = doubt.iter().flat_map(|s| &s.lite).try_for_each(|q| with.run(q).map(|_| ()));
        self.opens(self.dev.fork(true, 1), &[&with])
    }

    /// `dev` is refused, or has the tables of one of `ok`, or of the last commit. If its pages were not looked at when it opened, a read may
    /// refuse it later.
    fn opens(&mut self, dev: Sim, ok: &[&Sqlite]) -> Result<(), String> {
        let check = self.gen.rng.one_in(2);
        let Ok(db) = (if check { Sql::open_checked(dev) } else { Sql::open(dev) }) else {
            self.count("damaged copies refused");
            return Ok(());
        };
        let sh = self.sh.replace(Shell::new(db));
        let loud = std::mem::replace(&mut self.loud, false);
        self.unread = false;
        let found = self.found();
        let all: Vec<_> = ok.iter().copied().chain([&self.main]).map(|d| self.tables(d)).collect();
        if self.unread && !check {
            // the tables that can be read are still those of one state
            let some: Vec<_> = (0..TABLES).map(|i| self.found_table(i)).collect();
            (self.sh, self.loud) = (sh, loud);
            self.count("damaged copies refused by a read");
            let fits = |t: &Vec<Option<String>>| some.iter().zip(t).all(|(a, b)| a.as_ref().map_or(true, |a| a == b));
            return if all.iter().any(fits) { Ok(()) } else { Err(format!("a damaged copy answers\nfound:     {some:?}\nshould be: {all:?}")) };
        }
        (self.sh, self.loud) = (sh, loud);
        let found = found?;
        self.count("damaged copies opened");
        if all.contains(&found) { Ok(()) } else { Err(format!("a damaged copy opens (checked: {check})
found:     {found:?}
should be: {all:?}")) }
    }

    /// Opens a copy in which one block of the log, or any of the others, are from a while ago.
    fn age(&mut self) -> Result<(), String> {
        let rng = &mut self.gen.rng;
        let copy = self.dev.fork(rng.one_in(2), rng.below(1 << 40));
        let any = if self.flushes == Flushes::Two && rng.one_in(2) {
            (0..50).any(|_| copy.age(1 + rng.below(self.front as u64 - 1) as usize))
        } else {
            // mostly one: of many some are tables, or page 0, and then the rest is not looked at
            let mut left = *rng.pick(&[1, 1, 1, 2, 5, 100]);
            let used = copy.written(self.front);
            (0..10 * left).filter(|_| left > 0 && !used.is_empty() && copy.age(*rng.pick(&used)) && { left -= 1; true }).count() > 0
        };
        if any { self.opens(copy, &[]) } else { Ok(()) }
    }

    fn step(&mut self) -> Result<(), String> {
        let c = self.gen.rng.below(CONNS as u64) as usize;
        let k = self.gen.rng.below(12);
        match &self.conns[c] {
            State::Idle if k < 2 => {
                let r = self.ask(c, "BEGIN");
                if !matches!(r, Ok(Out::Done)) {
                    return Err(format!("BEGIN: {:?}", of_ours(&r)));
                }
                let at = Sqlite::open(":memory:");
                at.copy_from(&self.main);
                at.run("BEGIN").map_err(|e| format!("{e:?}"))?;
                self.conns[c] = State::Open { at, said: Vec::new(), wrote: false, since: self.commits };
                Ok(())
            }
            State::Open { .. } if k < 2 => self.commit(c),
            State::Open { .. } | State::Failed if k == 2 => {
                let r = self.ask(c, "ROLLBACK");
                self.conns[c] = State::Idle;
                self.count("rollbacks");
                if matches!(r, Ok(Out::Done)) { Ok(()) } else { Err(format!("ROLLBACK: {:?}", of_ours(&r))) }
            }
            _ => {
                let s = self.gen.next();
                self.statement(c, s)
            }
        }
    }

    fn statement(&mut self, c: usize, s: Stmt) -> Result<(), String> {
        let r = self.ask(c, &s.ours);
        let fault = self.dev.read_failed();
        let big = self.gen.profile.big;
        let told = |e: String| format!("{}\n{e}", s.ours);
        if self.dev.is_off() && matches!(r, Err(Fail::Store(DbError::Io | DbError::Read(_)) | Fail::Closed)) || ended(fault, &r) {
            let doubt = matches!((&self.conns[c], &r), (State::Idle, Err(Fail::Store(DbError::Io))) if s.changes);
            return self.power_cut(if doubt { vec![s] } else { vec![] });
        }
        if matches!(self.conns[c], State::Failed) {
            return match r {
                Err(Fail::RolledBack) => Ok(()),
                r => Err(told(format!("in a failed transaction: {:?}", of_ours(&r)))),
            };
        }
        if matches!(r, Err(Fail::Store(_) | Fail::Closed)) && !self.excused(&r) && self.hurt() {
            let doubt = matches!((&self.conns[c], &r), (State::Idle, Err(Fail::Store(DbError::Io))) if s.changes);
            return self.caught(if doubt { vec![s] } else { vec![] });
        }
        if let Err(Fail::Store(e)) = &r {
            // nothing of it may be left: a transaction is gone, a statement by itself did nothing
            let ok = (fault && matches!(e, DbError::Read(_))) || self.excused(&r);
            if !matches!(self.conns[c], State::Idle) {
                self.conns[c] = State::Failed;
            }
            self.count("refused by the store");
            return if ok { Ok(()) } else { Err(told(format!("the store: {e:?}"))) };
        }
        match &mut self.conns[c] {
            State::Idle => {
                compare(&self.main, &s, &r, big, &mut self.tally).map_err(told)?;
                self.commits += wrote(&r) as u64;
            }
            State::Open { at, said, wrote: w, .. } => {
                compare(at, &s, &r, big, &mut self.tally).map_err(told)?;
                *w |= wrote(&r);
                said.push((s, r));
            }
            State::Failed => unreachable!("answered above"),
        }
        Ok(())
    }

    fn commit(&mut self, c: usize) -> Result<(), String> {
        let r = self.ask(c, "COMMIT");
        let State::Open { said, wrote, since, .. } = std::mem::replace(&mut self.conns[c], State::Idle) else {
            unreachable!("called on an open one")
        };
        let fault = self.dev.read_failed();
        if self.dev.is_off() && matches!(r, Err(Fail::Store(DbError::Io | DbError::Read(_)))) || ended(fault, &r) {
            let doubt = matches!(r, Err(Fail::Store(DbError::Io)));
            return self.power_cut(if doubt { said.into_iter().filter(|s| s.1.is_ok()).map(|s| s.0).collect() } else { vec![] });
        }
        if matches!(r, Err(Fail::Store(DbError::Io | DbError::Read(_) | DbError::Corrupt(_) | DbError::Full) | Fail::Closed)) && self.hurt() {
            let doubt = matches!(r, Err(Fail::Store(DbError::Io)));
            return self.caught(if doubt { said.into_iter().filter(|s| s.1.is_ok()).map(|s| s.0).collect() } else { vec![] });
        }
        // a transaction that wrote commits if its statements, one after the other on what is committed now, are answered as they were
        let overtaken = wrote && self.commits > since;
        let now = Sqlite::open(":memory:");
        let mut differs = None;
        if wrote {
            now.copy_from(&self.main);
            let big = self.gen.profile.big;
            differs = said.iter().find_map(|(s, a)| {
                compare(&now, s, a, big, &mut BTreeMap::new()).err().map(|e| format!("run again at COMMIT: {}\n{e}", s.ours))
            });
        }
        match &r {
            Ok(Out::Done) => {
                if let Some(e) = differs {
                    return Err(e);
                }
                self.count(if overtaken { "commits after others, run again" } else { "commits" });
                if wrote {
                    self.main = now;
                    self.commits += 1;
                }
                Ok(())
            }
            Err(Fail::Store(DbError::Conflict)) if overtaken => {
                // `compare` lets some answers pass that are not the same, so it cannot call the second kind wrong
                self.count(if differs.is_some() { "conflicts" } else { "conflicts that SQLite does not see" });
                Ok(())
            }
            Err(Fail::Store(DbError::Read(_))) if fault => Ok(()),
            _ if self.excused(&r) => Ok(()),
            _ => Err(format!("COMMIT, wrote: {wrote}, others since: {}: {:?}", self.commits - since, of_ours(&r))),
        }
    }

    /// The device failed in a call; `doubt` is what a commit under way would have added.
    fn power_cut(&mut self, doubt: Vec<Stmt>) -> Result<(), String> {
        let r = self.ask(0, "SELECT 1");
        let read_only = matches!(r, Ok(_) | Err(Fail::RolledBack));
        if !read_only && !matches!(r, Err(Fail::Closed)) {
            return Err(format!("after the device failed: {:?}", of_ours(&r)));
        }
        self.sh = None;
        self.reset();
        self.count("power cuts");
        let db = loop {
            self.dev.crash();
            // it may go again while the database recovers
            self.dev.set_fuse(self.gen.rng.one_in(2).then(|| 1 + self.gen.rng.below(400)));
            match Sql::open(self.dev.clone()) {
                Ok(db) => break db,
                // the power may go in its last flush, too
                Err(_) if self.dev.is_off() => self.count("power cuts in recovery"),
                Err(_) if self.dev.read_failed() => self.count("bad reads in recovery"),
                Err(_) if self.hurt() => return self.caught(vec![]),
                Err(_) => return Err("cannot open what a crash left".into()),
            }
        };
        self.dev.set_fuse(None);
        self.dev.set_bad_reads(None);
        self.sh = Some(Shell::new(db));
        let before = self.tables(&self.main);
        let found = match self.found() {
            Err(_) if self.hurt() => return self.caught(vec![]),
            r => r?,
        };
        if found != before && !doubt.is_empty() {
            for s in &doubt {
                s.lite.iter().try_for_each(|q| self.main.run(q).map(|_| ())).map_err(|e| format!("in doubt: {}: {e:?}", s.ours))?;
            }
            self.count("commits in doubt that survived");
        }
        let after = self.tables(&self.main);
        if self.loud {
            println!("power cut; {} statements in doubt", doubt.len());
        }
        if found == after {
            return Ok(());
        }
        Err(format!("after a power cut, {} statements in doubt\nfound:  {found:?}\nbefore: {before:?}\nafter:  {after:?}", doubt.len()))
    }

    /// The tables, and which indexes there are.
    fn tables(&self, db: &Sqlite) -> Vec<Option<String>> {
        let dump = |i| {
            // the key is in the order of T's columns
            let by = ["a", "b, a", "k", "p, q"][i];
            match of_lite(db.run(&format!("SELECT * FROM {} ORDER BY {by}", table_name(i))), &Ok(Out::Done), "") {
                Answer::Rows(r) => Some(r),
                _ => None,
            }
        };
        let Ok(Got::Rows(ix)) = db.run("SELECT name FROM sqlite_master WHERE type = 'index' AND sql IS NOT NULL ORDER BY name") else {
            unreachable!("the catalogue can be read")
        };
        let ix = ix.iter().map(|r| text(vec![r[0].literal()])).collect();
        (0..TABLES).map(dump).chain([Some(ix)]).collect()
    }

    /// The same as we have it, booleans as SQLite's. No statement lists indexes, so each is tried.
    fn found(&mut self) -> Result<Vec<Option<String>>, String> {
        let mut ix = String::new();
        _ = self.ask(0, "BEGIN");
        for (i, n) in (0..TABLES).flat_map(|i| (0..3).map(move |n| (i, n))) {
            let t = table_name(i);
            let r = self.ask(0, &format!("CREATE INDEX {t}_i{n} ON {t} ({})", ["b", "c", "v", "q"][i]));
            if of_ours(&r) == Answer::Exists {
                ix += &format!("'{t}_i{n}'");
            }
        }
        _ = self.ask(0, "ROLLBACK");
        let mut all = self.found_tables()?;
        all.push(Some(ix));
        Ok(all)
    }

    fn found_tables(&mut self) -> Result<Vec<Option<String>>, String> {
        (0..TABLES).map(|i| self.found_table(i)).collect()
    }

    fn found_table(&mut self, i: usize) -> Result<Option<String>, String> {
        let r = self.ask(0, &format!("SELECT * FROM {}", table_name(i)));
        let r = r.map(|out| match out {
            Out::Rows(n, rows) => {
                let plain = |v| if let Val::Bool(b) = v { Val::Int(b as i64) } else { v };
                Out::Rows(n, rows.into_iter().map(|r| r.into_iter().map(plain).collect()).collect())
            }
            out => out,
        });
        match of_ours(&r) {
            Answer::Rows(r) => Ok(Some(r)),
            Answer::Missing => Ok(None),
            a => Err(format!("SELECT * FROM {} after a power cut: {a:?}", table_name(i))),
        }
    }

    fn all(&mut self, steps: u64) -> Result<(), String> {
        for i in 0..TABLES {
            let sql = Gen::create(i);
            let s = Stmt { ours: sql.clone(), lite: vec![sql], answer: 0, divides: false, changes: true, garbled: false };
            self.dev.set_bad_reads(None);
            self.statement(0, s)?;
        }
        let bad = (self.gen.rng.one_in(4)).then_some(200);
        let mut left = 0;
        if self.lies {
            let n = self.gen.rng.below(1500);
            let lie = if self.flushes == Flushes::Two && self.gen.rng.one_in(2) { Lie::Log(1 + n) } else { Lie::Pages(5 + n / 5) };
            self.dev.lie(self.front, lie);
        }
        for i in 0..steps {
            if self.lies && self.dev.lost() == 0 && self.gen.rng.one_in(40) {
                self.age().map_err(|e| format!("step {i}: {e}"))?;
            }
            if left == 0 {
                let most = if self.lies { *self.gen.rng.pick(&[900, 20_000]) } else { *self.gen.rng.pick(&[20, 150, 900]) };
                self.dev.set_fuse(Some(1 + self.gen.rng.below(most)));
                self.dev.set_bad_reads(bad);
                left = 1;
            }
            let cuts = self.tally.get("power cuts").copied();
            self.step().map_err(|e| format!("step {i}: {e}"))?;
            if self.over {
                return Ok(());
            }
            if self.tally.get("power cuts").copied() != cuts {
                left = 0;
            }
        }
        // an orderly end, at last
        self.dev.set_fuse(None);
        self.dev.set_bad_reads(None);
        self.reset();
        self.sh = None;
        if self.hurt() {
            return self.opens(self.dev.fork(true, 1), &[]);
        }
        let last = Sql::open(self.dev.clone());
        if self.hurt() {
            // the write was lost in this very open
            self.sh = None;
            return self.opens(self.dev.fork(true, 1), &[]);
        }
        self.sh = Some(Shell::new(last.map_err(|e| format!("the last open: {:?}", e.why))?));
        let (a, b) = (self.found()?, self.tables(&self.main));
        if a == b { Ok(()) } else { Err(format!("at the end\nfound: {a:?}\nshould be: {b:?}")) }
    }
}

/// A read that failed where a checkpoint needs a table ends the store's life, as a failed write does (`docs/db/disk/design.md`, "What is not
/// covered"): then the same is asked of it as of a power cut.
fn ended(fault: bool, r: &Result<Out, Fail>) -> bool {
    fault && matches!(r, Err(Fail::Store(DbError::Io)))
}

fn one(seed: u64, steps: u64, loud: bool, lies: bool) -> (BTreeMap<String, u64>, Result<(), String>) {
    let mut run = Run::new(seed, loud, lies);
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| run.all(steps)));
    let r = r.unwrap_or_else(|e| Err(format!("panic: {:?}", e.downcast_ref::<String>())));
    (run.tally, r)
}

/// The program itself on a file, killed at a random moment: what it leaves must be the state after one of the transactions sent, none
/// before the last it answered for. The system lives on, so this tests the program, not the drive.
fn kill(dbsh: &str, dir: &std::path::Path, rounds: u64, flushes: Flushes) {
    use std::io::{BufRead, Write};
    use std::process::{Command, Stdio};
    let file = dir.join(format!("db-stress-{}", std::process::id()));
    let shell = |input: Stdio| {
        let mut c = Command::new(dbsh);
        c.args(["--mode", "quote", "--log-mib", "1", "--pages-mib", "8"]);
        if flushes == Flushes::One {
            c.arg("--one-flush");
        }
        c.arg(&file).stdin(input).stdout(Stdio::piped()).stderr(Stdio::null());
        c
    };
    let mut gen = Gen::new(rounds, Profile::default());
    let main = Sqlite::open(":memory:");
    let dump = |db: &Sqlite| -> Vec<String> {
        let keys = ["a", "b, a", "k", "p, q"];
        let of = |i: usize| of_lite(db.run(&format!("SELECT * FROM {} ORDER BY {}", table_name(i), keys[i])), &Ok(Out::Done), "");
        (0..TABLES).map(|i| if let Answer::Rows(r) = of(i) { r } else { "no table\n".into() }).collect()
    };
    let (mut early, mut late) = (0, 0);
    for round in 0..rounds {
        // the transactions to send, what they are to SQLite, and the state after each
        let (mut sent, mut lite, mut states) = (Vec::new(), Vec::new(), vec![dump(&main)]);
        let copy = Sqlite::open(":memory:");
        copy.copy_from(&main);
        if round == 0 {
            let all: Vec<String> = (0..TABLES).map(Gen::create).collect();
            all.iter().for_each(|q| _ = copy.run(q).expect("SQLite"));
            sent.push(format!("BEGIN; {}; COMMIT;", all.join("; ")));
            lite.push(all);
            states.push(dump(&copy));
        }
        while sent.len() < 300 {
            let (mut text, mut done) = (String::from("BEGIN;\n"), Vec::new());
            for _ in 0..1 + gen.rng.below(3) {
                let s = gen.next();
                // division by zero is an error here only, and a DROP would leave little to compare
                if !s.changes || s.garbled || s.divides || s.ours.starts_with("DROP TABLE") {
                    continue;
                }
                copy.run("SAVEPOINT s").expect("SQLite");
                let ok = s.lite.iter().all(|q| copy.run(q).is_ok());
                // numbers that grow end in an overflow, an error here only
                let large = has_large(&copy);
                if !ok || large {
                    copy.run("ROLLBACK TO s").expect("SQLite");
                } else {
                    done.extend(s.lite);
                }
                copy.run("RELEASE s").expect("SQLite");
                if !large {
                    text += &gen.dress(&s.ours);
                }
            }
            sent.push(text + "COMMIT;");
            lite.push(done);
            states.push(dump(&copy));
        }
        let mut child = shell(Stdio::piped()).spawn().expect("dbsh runs");
        let mut to = child.stdin.take().expect("a pipe");
        let from = std::io::BufReader::new(child.stdout.take().expect("a pipe"));
        let script: String = sent.iter().enumerate().map(|(i, t)| format!("{t}\nSELECT 'done', {i};\n")).collect();
        let writer = std::thread::spawn(move || _ = to.write_all(script.as_bytes()));
        let after = gen.rng.below(sent.len() as u64 + 20) as usize;
        let nap = std::time::Duration::from_micros(gen.rng.below(1000));
        let mut acked = 0;
        for line in from.lines() {
            if let Some(n) = line.expect("UTF-8").strip_prefix("'done',") {
                acked = n.parse::<usize>().expect("a number") + 1;
                if acked == after {
                    std::thread::sleep(nap);
                    child.kill().expect("it can be killed");
                }
            }
        }
        child.wait().expect("it ends");
        writer.join().expect("it does not panic");
        let found: Vec<String> = (0..TABLES)
            .map(|i| {
                let r = shell(Stdio::null()).arg(format!("SELECT * FROM {}", table_name(i))).output().expect("dbsh runs");
                match r.status.code() {
                    Some(0) => String::from_utf8(r.stdout).expect("UTF-8").replace("TRUE", "1").replace("FALSE", "0"),
                    Some(1) => "no table\n".into(),
                    c => panic!("round {round}: the database does not open: {c:?}"),
                }
            })
            .collect();
        let Some(at) = (acked..states.len()).find(|&i| states[i] == found) else {
            println!("round {round}: {acked} transactions answered of {}, and what is there is the state after none from there on: {}", sent.len(), file.display());
            sent.iter().take(acked + 2).for_each(|t| println!("{t}"));
            println!("found {found:?}\nafter the last answered {:?}", states[acked]);
            std::process::exit(1);
        };
        if at == acked { early += 1 } else { late += 1 }
        // SQLite goes where ours is. States can be equal, but then only an index can be amiss, and that changes no answer
        lite[..at].iter().flatten().for_each(|q| _ = main.run(q).expect("SQLite"));
    }
    std::fs::remove_file(&file).expect("it is there");
    println!("{rounds} kills, {flushes:?} flush(es) a commit: {early} left the last transaction answered, {late} one after it; no difference");
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let loud = args.first().is_some_and(|a| a == "--show");
    if let [k, dbsh, dir, rest @ ..] = &args[..] {
        if k == "--kill" {
            let rounds = rest.first().map_or(40, |a| a.parse().expect("a number"));
            return [Flushes::Two, Flushes::One].map(|f| kill(dbsh, std::path::Path::new(dir), rounds, f)).into_iter().collect();
        }
    }
    let lies = args.first().is_some_and(|a| a == "--lies");
    let num = |i: usize, or: u64| args.get(i + (loud || lies) as usize).map_or(or, |a| a.parse().expect("a number"));
    if loud {
        let (tally, r) = one(num(0, 1), num(1, 2000), true, false);
        println!("{tally:?}\n{r:?}");
        return;
    }
    let (from, n, steps) = (num(0, 1), num(1, 40), num(2, 2000));
    let next = std::sync::atomic::AtomicU64::new(from);
    let all = std::sync::Mutex::new((BTreeMap::<String, u64>::new(), 0));
    let lanes = std::thread::available_parallelism().map_or(1, |n| n.get());
    std::thread::scope(|s| {
        for _ in 0..lanes {
            s.spawn(|| loop {
                let seed = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                if seed >= from + n {
                    return;
                }
                let (tally, r) = one(seed, steps, false, lies);
                let mut a = all.lock().expect("no panic holds it");
                tally.into_iter().for_each(|(k, v)| *a.0.entry(k).or_default() += v);
                if let Err(e) = r {
                    a.1 += 1;
                    println!("seed {seed}: {}\n", e.chars().take(3000).collect::<String>());
                }
            });
        }
    });
    let (tally, bad) = all.into_inner().expect("no panic held it");
    tally.iter().for_each(|(k, v)| println!("{v:>9} {k}"));
    println!("seeds {from} to {}, {steps} steps each: {bad} differences", from + n - 1);
    std::process::exit((bad > 0) as i32);
}
