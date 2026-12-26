//! The system's SQLite, to compare with: a few calls of its C interface, and a VFS that counts the calls on its files as `count` does on
//! ours. Only the benchmark and the stress run link it.
#![allow(unsafe_code)]
use crate::count::{slower, Io};
use db_query::val::{Val, Value};
use std::cell::{Cell, RefCell};
use std::ffi::{c_char, c_int, c_void, CStr, CString};
use std::ptr::{null, null_mut};
use std::time::Instant;

/// As in `sqlite3.h`; `Ptr` stands for the methods that are only copied.
type Ptr = *const c_void;

#[repr(C)]
#[derive(Clone, Copy)]
struct Methods {
    version: c_int,
    close: Ptr,
    read: unsafe extern "C" fn(*mut File, *mut c_void, c_int, i64) -> c_int,
    write: unsafe extern "C" fn(*mut File, *const c_void, c_int, i64) -> c_int,
    truncate: Ptr,
    sync: unsafe extern "C" fn(*mut File, c_int) -> c_int,
    rest: [Ptr; 13],
}

/// A `sqlite3_file`: the VFS's own data follow.
#[repr(C)]
struct File {
    methods: *const Methods,
}

type Open = unsafe extern "C" fn(*mut Vfs, *const c_char, *mut File, c_int, *mut c_int) -> c_int;
type Delete = unsafe extern "C" fn(*mut Vfs, *const c_char, c_int) -> c_int;

#[repr(C)]
struct Vfs {
    version: c_int,
    file_size: c_int,
    max_path: c_int,
    next: *mut Vfs,
    name: *const c_char,
    data: *mut c_void,
    open: Open,
    delete: Delete,
    rest: [Ptr; 14],
}

/// The methods of a counted file. SQLite sees the first field; the others say what is below.
#[repr(C)]
struct Wrapped {
    ours: Methods,
    below: *const Methods,
    is_log: bool,
}

#[link(name = "sqlite3")]
extern "C" {
    fn sqlite3_vfs_find(name: *const c_char) -> *mut Vfs;
    fn sqlite3_vfs_register(v: *mut Vfs, default: c_int) -> c_int;
    fn sqlite3_open_v2(name: *const c_char, db: *mut *mut c_void, flags: c_int, vfs: *const c_char) -> c_int;
    fn sqlite3_close(db: *mut c_void) -> c_int;
    fn sqlite3_errmsg(db: *mut c_void) -> *const c_char;
    fn sqlite3_extended_errcode(db: *mut c_void) -> c_int;
    fn sqlite3_changes(db: *mut c_void) -> c_int;
    fn sqlite3_libversion() -> *const c_char;
    fn sqlite3_prepare_v2(db: *mut c_void, sql: *const c_char, n: c_int, st: *mut *mut c_void, tail: *mut *const c_char) -> c_int;
    fn sqlite3_step(st: *mut c_void) -> c_int;
    fn sqlite3_reset(st: *mut c_void) -> c_int;
    fn sqlite3_finalize(st: *mut c_void) -> c_int;
    fn sqlite3_stmt_readonly(st: *mut c_void) -> c_int;
    fn sqlite3_bind_blob(st: *mut c_void, i: c_int, d: *const c_void, n: c_int, free: isize) -> c_int;
    fn sqlite3_column_count(st: *mut c_void) -> c_int;
    fn sqlite3_column_type(st: *mut c_void, i: c_int) -> c_int;
    fn sqlite3_column_int64(st: *mut c_void, i: c_int) -> i64;
    fn sqlite3_column_double(st: *mut c_void, i: c_int) -> f64;
    fn sqlite3_column_blob(st: *mut c_void, i: c_int) -> *const c_void;
    fn sqlite3_column_bytes(st: *mut c_void, i: c_int) -> c_int;
    fn sqlite3_backup_init(to: *mut c_void, to_name: *const c_char, from: *mut c_void, from_name: *const c_char) -> *mut c_void;
    fn sqlite3_backup_step(b: *mut c_void, pages: c_int) -> c_int;
    fn sqlite3_backup_finish(b: *mut c_void) -> c_int;
}

const ROW: c_int = 100;
const DONE: c_int = 101;
/// `SQLITE_TRANSIENT`: SQLite copies what is bound.
const COPY: isize = -1;

thread_local! {
    static MAIN: Cell<Io> = Cell::default();
    static LOG: Cell<Io> = Cell::default();
    /// One wrapper for each table of methods below and each kind of file; SQLite may hold on to them, so they are never freed.
    static WRAPPED: RefCell<Vec<&'static Wrapped>> = const { RefCell::new(Vec::new()) };
}

fn note(is_log: bool, f: impl FnOnce(&mut Io)) {
    let c = if is_log { &LOG } else { &MAIN };
    c.with(|c| {
        let mut io = c.get();
        f(&mut io);
        c.set(io);
    });
}

// SAFETY of the four below: SQLite calls them only on files `open` prepared, whose `methods` are the first field of a `Wrapped`.
unsafe fn wrapped(f: *mut File) -> &'static Wrapped {
    unsafe { &*(*f).methods.cast::<Wrapped>() }
}

unsafe extern "C" fn read(f: *mut File, to: *mut c_void, n: c_int, at: i64) -> c_int {
    let (w, t) = (unsafe { wrapped(f) }, Instant::now());
    let r = unsafe { ((*w.below).read)(f, to, n, at) };
    note(w.is_log, |io| {
        io.reads += 1;
        io.read_bytes += n as u64;
        io.read_ns += t.elapsed().as_nanos() as u64;
    });
    r
}

unsafe extern "C" fn write(f: *mut File, d: *const c_void, n: c_int, at: i64) -> c_int {
    let (w, t) = (unsafe { wrapped(f) }, Instant::now());
    let r = unsafe { ((*w.below).write)(f, d, n, at) };
    note(w.is_log, |io| {
        io.writes += 1;
        io.write_bytes += n as u64;
        io.write_ns += t.elapsed().as_nanos() as u64;
    });
    r
}

unsafe extern "C" fn sync(f: *mut File, flags: c_int) -> c_int {
    let (w, t) = (unsafe { wrapped(f) }, Instant::now());
    let r = unsafe { ((*w.below).sync)(f, flags) };
    slower();
    note(w.is_log, |io| {
        io.flushes += 1;
        io.flush_ns += t.elapsed().as_nanos() as u64;
    });
    r
}

unsafe fn below() -> *mut Vfs {
    // the default VFS stays the default: ours is registered beside it
    unsafe { sqlite3_vfs_find(null()) }
}

unsafe extern "C" fn delete(_: *mut Vfs, name: *const c_char, sync_dir: c_int) -> c_int {
    let t = Instant::now();
    let v = unsafe { below() };
    let r = unsafe { ((*v).delete)(v, name, sync_dir) };
    if sync_dir != 0 {
        note(true, |io| {
            io.flushes += 1;
            io.flush_ns += t.elapsed().as_nanos() as u64;
        });
    }
    r
}

unsafe extern "C" fn open(_: *mut Vfs, name: *const c_char, f: *mut File, flags: c_int, out: *mut c_int) -> c_int {
    const DATABASE: c_int = 0x100;
    const JOURNAL_OR_WAL: c_int = 0x800 | 0x80000;
    let v = unsafe { below() };
    let r = unsafe { ((*v).open)(v, name, f, flags, out) };
    let m = unsafe { (*f).methods };
    // temporary files (a statement's journal, a sort) are never flushed and are not counted
    if r == 0 && !m.is_null() && flags & (DATABASE | JOURNAL_OR_WAL) != 0 {
        let is_log = flags & JOURNAL_OR_WAL != 0;
        WRAPPED.with(|all| {
            let mut all = all.borrow_mut();
            let w = all.iter().copied().find(|w| w.below == m && w.is_log == is_log).unwrap_or_else(|| {
                let ours = Methods { read, write, sync, ..unsafe { *m } };
                all.push(Box::leak(Box::new(Wrapped { ours, below: m, is_log })));
                all[all.len() - 1]
            });
            unsafe { (*f).methods = (w as *const Wrapped).cast() };
        });
    }
    r
}

/// The counted VFS, registered on first use.
fn vfs() -> *const c_char {
    static ONCE: std::sync::Once = std::sync::Once::new();
    ONCE.call_once(|| unsafe {
        let v = below();
        assert!(!v.is_null() && (*v).version >= 1);
        // SAFETY: `rest` covers the fields of version 3, which every SQLite since 3.7.6 has
        assert!((*v).version == 3);
        let ours = Vfs { next: null_mut(), name: c"counted".as_ptr(), open, delete, ..std::ptr::read(v) };
        assert_eq!(sqlite3_vfs_register(Box::into_raw(Box::new(ours)), 0), 0);
    });
    c"counted".as_ptr()
}

pub fn version() -> String {
    unsafe { CStr::from_ptr(sqlite3_libversion()) }.to_string_lossy().into_owned()
}

/// The calls of this thread so far: on logs and journals, and on database files.
pub fn io() -> (Io, Io) {
    (LOG.get(), MAIN.get())
}

/// What SQLite has and we have not.
#[derive(Clone, Debug, PartialEq)]
pub enum Cel {
    Val(Vec<u8>),
    Int(i64),
    Null,
    Real(f64),
}

impl Cel {
    pub fn literal(&self) -> Vec<u8> {
        match self {
            Cel::Null => crate::shell::literal(&Val::Null),
            Cel::Int(i) => crate::shell::literal(&Val::Int(*i)),
            Cel::Val(t) => crate::shell::literal(&(Val::Text(t.clone()) as Value)),
            Cel::Real(x) => format!("REAL {x}").into(),
        }
    }
}

#[derive(Debug, PartialEq)]
pub enum Got {
    Rows(Vec<Vec<Cel>>),
    Count(u64),
}

/// An extended result code and its message.
#[derive(Debug, PartialEq, Clone)]
pub struct Error(pub i32, pub String);

pub const UNIQUE: [i32; 2] = [1555, 2067];
pub const NOT_NULL: i32 = 1299;

pub struct Sqlite(*mut c_void);

pub struct Stmt<'a> {
    db: &'a Sqlite,
    st: *mut c_void,
}

impl Sqlite {
    /// A database file, or `:memory:`.
    pub fn open(name: &str) -> Sqlite {
        const READWRITE_CREATE: c_int = 6;
        let (mut db, name) = (null_mut(), CString::new(name).unwrap());
        let r = unsafe { sqlite3_open_v2(name.as_ptr(), &mut db, READWRITE_CREATE, vfs()) };
        assert_eq!(r, 0, "SQLite cannot open {name:?}");
        Sqlite(db)
    }

    fn error(&self) -> Error {
        unsafe { Error(sqlite3_extended_errcode(self.0), CStr::from_ptr(sqlite3_errmsg(self.0)).to_string_lossy().into_owned()) }
    }

    pub fn prepare(&self, sql: &str) -> Result<Stmt<'_>, Error> {
        let mut st = null_mut();
        let r = unsafe { sqlite3_prepare_v2(self.0, sql.as_ptr().cast(), sql.len() as c_int, &mut st, null_mut()) };
        if r != 0 {
            return Err(self.error());
        }
        assert!(!st.is_null(), "no statement: {sql}");
        Ok(Stmt { db: self, st })
    }

    /// Runs one statement.
    pub fn run(&self, sql: &str) -> Result<Got, Error> {
        self.prepare(sql)?.run(&[])
    }

    /// Makes this database, which has no open transaction, a copy of `from`.
    pub fn copy_from(&self, from: &Sqlite) {
        unsafe {
            let b = sqlite3_backup_init(self.0, c"main".as_ptr(), from.0, c"main".as_ptr());
            assert!(!b.is_null(), "{:?}", self.error());
            assert_eq!(sqlite3_backup_step(b, -1), DONE);
            assert_eq!(sqlite3_backup_finish(b), 0);
        }
    }
}

impl Drop for Sqlite {
    fn drop(&mut self) {
        unsafe { sqlite3_close(self.0) };
    }
}

impl Stmt<'_> {
    /// Binds byte strings to the first parameters and runs it to its end.
    pub fn run(&mut self, args: &[&[u8]]) -> Result<Got, Error> {
        for (i, a) in args.iter().enumerate() {
            // SAFETY: SQLite copies the bytes before it returns
            let r = unsafe { sqlite3_bind_blob(self.st, i as c_int + 1, a.as_ptr().cast(), a.len() as c_int, COPY) };
            assert_eq!(r, 0);
        }
        let cols = unsafe { sqlite3_column_count(self.st) };
        let mut rows = Vec::new();
        let r = loop {
            match unsafe { sqlite3_step(self.st) } {
                ROW => rows.push((0..cols).map(|i| self.cell(i)).collect()),
                DONE if cols > 0 => break Ok(Got::Rows(rows)),
                // the count of a statement that changes no rows is the last one's
                DONE if unsafe { sqlite3_stmt_readonly(self.st) } != 0 => break Ok(Got::Count(0)),
                DONE => break Ok(Got::Count(unsafe { sqlite3_changes(self.db.0) } as u64)),
                _ => break Err(self.db.error()),
            }
        };
        unsafe { sqlite3_reset(self.st) };
        r
    }

    fn cell(&self, i: c_int) -> Cel {
        unsafe {
            match sqlite3_column_type(self.st, i) {
                1 => Cel::Int(sqlite3_column_int64(self.st, i)),
                2 => Cel::Real(sqlite3_column_double(self.st, i)),
                5 => Cel::Null,
                _ => {
                    let p = sqlite3_column_blob(self.st, i).cast::<u8>();
                    let n = sqlite3_column_bytes(self.st, i) as usize;
                    // SAFETY: the bytes are SQLite's until the next step; an empty value may have no address
                    Cel::Val(if n == 0 { Vec::new() } else { std::slice::from_raw_parts(p, n).to_vec() })
                }
            }
        }
    }
}

impl Drop for Stmt<'_> {
    fn drop(&mut self) {
        unsafe { sqlite3_finalize(self.st) };
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn runs_copies_and_counts() {
        let p = std::env::temp_dir().join(format!("db-cli-sqlite-{}", std::process::id()));
        let db = Sqlite::open(p.to_str().unwrap());
        db.run("CREATE TABLE t (a INTEGER PRIMARY KEY, b TEXT NOT NULL)").unwrap();
        let (l, m) = io();
        assert!(m.writes > 0 && m.flushes > 0 && l.writes > 0 && l.flushes > 0);
        assert_eq!(db.run("INSERT INTO t VALUES (1, 'x'), (2, '')").unwrap(), Got::Count(2));
        assert_eq!(db.run("INSERT INTO t VALUES (1, 'x')").unwrap_err().0, UNIQUE[0]);
        assert_eq!(db.run("INSERT INTO t VALUES (3, NULL)").unwrap_err().0, NOT_NULL);
        let copy = Sqlite::open(":memory:");
        copy.copy_from(&db);
        let rows = vec![vec![Cel::Int(1), Cel::Val(b"x".to_vec())], vec![Cel::Int(2), Cel::Val(vec![])]];
        assert_eq!(copy.run("SELECT * FROM t").unwrap(), Got::Rows(rows));
        assert_eq!(copy.prepare("SELECT ?1, 1.5, NULL").unwrap().run(&[b"k"]).unwrap(), Got::Rows(vec![vec![Cel::Val(b"k".to_vec()), Cel::Real(1.5), Cel::Null]]));
        drop(db);
        std::fs::remove_file(&p).unwrap();
    }
}
