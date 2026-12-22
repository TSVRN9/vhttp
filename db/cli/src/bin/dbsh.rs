//! `dbsh FILE [SQL..]`: SQL on a database file. docs/db/cli.md.
#![forbid(unsafe_code)]
use db_cli::adopt::{adopt, schemas};
use db_cli::backup::{backup, compact, compact_with};
use db_cli::count::{Io, Tallies};
use db_cli::files::{grow, open, open_or_create, Dev, Flushes, Size};
use db_cli::shell::{damage, first, is_blank, show, why, Mode, Shell};
use dbkv::session::Sql;
use std::io::{self, BufRead, IsTerminal, Write};
use std::path::PathBuf;
use std::process::ExitCode;
use std::time::Instant;

const USAGE: &str = "usage: dbsh [options] FILE [SQL..]
Runs each SQL text, or statements from standard input. Makes the database if it is not there.
  --mode list|quote|table  how rows are written (table at a terminal, else list)
  --bail                   stop at the first error
  --stats                  after each statement: time and what the devices were asked
  --log-mib N, --pages-mib N  sizes of a new database (4, 64)
  --one-flush              a new database: a commit flushes once and not twice; if the drive loses a write
                           that it said was done, the last commits may be gone without a word
  --cache-mib N            memory for pages (8)
  --grow-mib N             first make an existing database's file longer by this
  --check                  read every page of an existing database before anything else
  --adopt                  the file comes from elsewhere: first make sure that it holds tables and nothing else";

const HELP: &str = "Statements end with a semicolon. Commands, a line each:
  .check         read every page in use from the drive and name the damaged ones
  .conn N        use connection N, each with a transaction of its own
  .mode list|quote|table
  .open          close the database and open it again, as after an error of the device
  .backup FILE   copy what is committed now into a new database file
  .compact [N]   make the file as small as what it holds allows, with a log of N MiB if that is said; ends all open transactions
  .schema        the statements that make the tables and indexes
  .stats on|off  time and device calls of each statement
  .quit";

struct App {
    path: PathBuf,
    /// Every page is read at an open.
    check: bool,
    /// The pages to keep in memory, if that was said.
    cache: Option<usize>,
    /// `None` when the last `.open` failed.
    sh: Option<(Shell<Dev>, Tallies)>,
    mode: Mode,
    stats: bool,
    failed: bool,
}

fn shell(db: Sql<Dev>, cache: Option<usize>) -> Shell<Dev> {
    if let Some(n) = cache {
        db.set_cache(n);
    }
    Shell::new(db)
}

fn mode_of(s: &str) -> Option<Mode> {
    Some(match s {
        "list" => Mode::List,
        "quote" => Mode::Quote,
        "table" => Mode::Table,
        _ => return None,
    })
}

impl App {
    fn error(&mut self, e: &str) {
        self.failed = true;
        eprintln!("error: {e}");
    }

    fn sql(&mut self, sql: &[u8]) -> io::Result<()> {
        let Some((sh, t)) = &mut self.sh else {
            self.error("no database is open");
            return Ok(());
        };
        let (l, p, start) = (t.log.get(), t.pages.get(), Instant::now());
        let r = sh.run(sql);
        let (l, p, took) = (t.log.get().since(l), t.pages.get().since(p), start.elapsed());
        match r {
            Ok(r) => {
                let mut out = io::BufWriter::new(io::stdout().lock());
                show(&mut out, self.mode, &r)?;
                out.flush()?;
            }
            Err(e) => self.error(&why(&e)),
        }
        if self.stats {
            let d = |n, i: Io| format!("{n}: {} reads, {} writes", i.reads, i.writes);
            eprintln!("{:.3} ms; {}; {}; {} flushes", took.as_secs_f64() * 1e3, d("log", l), d("pages", p), l.flushes);
        }
        Ok(())
    }

    /// Reads every page in use from the drive and names the damaged ones.
    fn check(&mut self) {
        let Some((sh, _)) = &self.sh else { return self.error("no database is open") };
        let (mut from, mut bad, mut logged) = (Some(0), Vec::new(), 0);
        while let Some(p) = from {
            let Some(s) = sh.db.check(p, 1024) else { return self.error("the device failed; .open the database again") };
            bad.extend(s.bad);
            logged += s.logged;
            from = s.next;
        }
        if bad.is_empty() {
            match logged {
                0 => println!("ok"),
                n => println!("ok, but for {n} pages not read: only the log has them so far"),
            }
        }
        for d in &bad {
            self.error(&damage(d));
        }
    }

    /// Opens the file again.
    fn open(&mut self) {
        // the old handle holds the file's lock
        self.sh = None;
        match open(&self.path, self.check) {
            Ok((db, t)) => self.sh = Some((shell(db, self.cache), t)),
            Err(e) => self.error(&e),
        }
    }

    /// A command; `false` ends the shell.
    fn command(&mut self, line: &str) -> bool {
        match line.split_whitespace().collect::<Vec<_>>()[..] {
            [".quit" | ".exit"] => return false,
            [".help"] => println!("{HELP}"),
            [".stats", s @ ("on" | "off")] => self.stats = s == "on",
            [".mode", m] if mode_of(m).is_some() => self.mode = mode_of(m).unwrap_or(self.mode),
            [".conn", n] if n.parse::<u64>().is_ok() => match &mut self.sh {
                Some((sh, _)) => sh.switch(n.parse().unwrap_or(0)),
                None => self.error("no database is open"),
            },
            [".open"] => self.open(),
            [".backup", ..] => {
                // a name may have blanks in it
                let to = PathBuf::from(line.trim().trim_start_matches(".backup").trim());
                let r = match &mut self.sh {
                    _ if to.as_os_str().is_empty() => Err("no file named".into()),
                    Some((sh, _)) => backup(&mut sh.source(), &self.path, &to),
                    None => Err("no database is open".into()),
                };
                if let Err(e) = r {
                    self.error(&e);
                }
            }
            [".compact", ref n @ ..] if n.len() <= 1 && n.iter().all(|n| n.parse::<u64>().is_ok_and(|n| (1..=1 << 20).contains(&n))) => {
                self.sh = None;
                let log = n.first().and_then(|n| n.parse::<u64>().ok());
                match log.map_or_else(|| compact(&self.path), |n| compact_with(&self.path, n * 256)) {
                    Ok((a, b)) => eprintln!("{} KiB, before {} KiB", b / 1024, a / 1024),
                    Err(e) => self.error(&e),
                }
                self.open();
            }
            [".check"] => self.check(),
            [".schema"] => match &mut self.sh {
                Some((sh, _)) => match schemas(&mut sh.source()) {
                    Ok(all) => {
                        for s in all {
                            println!("{};", String::from_utf8_lossy(&s));
                        }
                    }
                    Err(e) => self.error(&e),
                },
                None => self.error("no database is open"),
            },
            _ => self.error("no such command; .help lists them"),
        }
        true
    }

    /// Runs the whole statements at the front of `text` and returns what is left.
    fn text(&mut self, mut text: &[u8], bail: bool) -> io::Result<Vec<u8>> {
        while let Some((s, rest)) = first(text) {
            text = rest;
            if !is_blank(s) {
                self.sql(s)?;
            }
            if self.failed && bail {
                return Ok(Vec::new());
            }
        }
        Ok(if is_blank(text) { Vec::new() } else { text.to_vec() })
    }

    fn lines(&mut self, bail: bool) -> io::Result<()> {
        let tty = io::stdin().is_terminal();
        let mut text = Vec::new();
        loop {
            if tty {
                print!("{}", if text.is_empty() { "db> " } else { "..> " });
                io::stdout().flush()?;
            }
            let mut line = Vec::new();
            let end = io::stdin().lock().read_until(b'\n', &mut line)? == 0;
            if end {
                // the last statement needs no semicolon
                return if text.is_empty() { Ok(()) } else { self.sql(&text) };
            }
            if text.is_empty() && line.first() == Some(&b'.') {
                if !self.command(&String::from_utf8_lossy(&line)) {
                    return Ok(());
                }
            } else {
                text.extend(line);
                // only a line with a semicolon can end a statement: a long one costs no scan a line
                if text.iter().rposition(|&c| c == b';').is_some() || is_blank(&text) {
                    text = self.text(&text, bail)?;
                }
            }
            if self.failed && bail {
                return Ok(());
            }
        }
    }
}

fn main() -> ExitCode {
    let usage = |e: &str| {
        eprintln!("dbsh: {e}\n{USAGE}");
        ExitCode::from(2)
    };
    let mut args = std::env::args_os().skip(1).peekable();
    let (mut size, mut mode, mut bail, mut stats, mut check, mut foreign) = (Size::default(), None, false, false, false, false);
    let (mut longer, mut cache, mut flushes) = (0, None, Flushes::Two);
    while let Some(a) = args.next_if(|a| a.as_encoded_bytes().starts_with(b"--")) {
        let a = a.to_string_lossy().into_owned();
        let mib = |v: Option<std::ffi::OsString>| {
            v.and_then(|v| v.to_str()?.parse::<u64>().ok()).filter(|n| (1..=1 << 20).contains(n)).map(|n| n * 256)
        };
        match a.as_str() {
            "--" => break,
            "--bail" => bail = true,
            "--stats" => stats = true,
            "--check" => check = true,
            "--adopt" => foreign = true,
            "--one-flush" => flushes = Flushes::One,
            "--help" => {
                println!("{USAGE}\n\n{HELP}");
                return ExitCode::SUCCESS;
            }
            "--mode" => match args.next().and_then(|m| mode_of(m.to_str()?)) {
                Some(m) => mode = Some(m),
                None => return usage("--mode list|quote|table"),
            },
            "--log-mib" | "--pages-mib" | "--grow-mib" | "--cache-mib" => match mib(args.next()) {
                Some(n) if a == "--log-mib" => size.log = n,
                Some(n) if a == "--pages-mib" => size.pages = n,
                Some(n) if a == "--cache-mib" => cache = Some(n as usize),
                Some(n) => longer = n,
                None => return usage(&format!("{a} needs a number of MiB")),
            },
            _ => return usage(&format!("no option {a}")),
        }
    }
    let Some(path) = args.next() else { return usage("no file named") };
    let path = PathBuf::from(path);
    let ready = if longer > 0 { grow(&path, longer) } else { Ok(()) };
    let sh = match ready.and_then(|()| if foreign { adopt(&path) } else { open_or_create(&path, size, flushes, check) }) {
        Ok((db, t)) => {
            if flushes == Flushes::One && db.flushes() != flushes {
                eprintln!("dbsh: {}: made with two flushes a commit, and keeps them: --one-flush is for a new file", path.display());
            }
            Some((shell(db, cache), t))
        }
        Err(e) => {
            eprintln!("dbsh: {e}");
            return ExitCode::from(2);
        }
    };
    let mode = mode.unwrap_or(if io::stdout().is_terminal() { Mode::Table } else { Mode::List });
    let mut app = App { path, check, cache, sh, mode, stats, failed: false };
    let r = if args.peek().is_some() {
        args.try_for_each(|sql| {
            let rest = app.text(sql.as_encoded_bytes(), bail)?;
            if !rest.is_empty() && !(app.failed && bail) {
                app.sql(&rest)?;
            }
            Ok(())
        })
    } else {
        app.lines(bail)
    };
    match r {
        // whoever read the answers has gone
        Err(e) if e.kind() == io::ErrorKind::BrokenPipe => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("dbsh: {e}");
            ExitCode::FAILURE
        }
        Ok(()) if app.failed => ExitCode::FAILURE,
        Ok(()) => ExitCode::SUCCESS,
    }
}
