//! A device that counts what is asked of it and how long that takes.
use db_disk::disk::{Disk, IoError, BLOCK};
use std::cell::Cell;
use std::rc::Rc;
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
use std::time::{Duration, Instant};

/// What each flush takes longer than the drive needs, in microseconds, here and in SQLite's files: to see what a slower drive would do.
pub static SLOWER: AtomicU64 = AtomicU64::new(0);

pub fn slower() {
    let us = SLOWER.load(Relaxed);
    if us > 0 {
        std::thread::sleep(Duration::from_micros(us));
    }
}

/// Calls and nanoseconds, by kind.
#[derive(Clone, Copy, Default, Debug)]
pub struct Io {
    pub reads: u64,
    pub writes: u64,
    pub flushes: u64,
    pub read_bytes: u64,
    pub write_bytes: u64,
    pub read_ns: u64,
    pub write_ns: u64,
    pub flush_ns: u64,
}

impl Io {
    fn zip(self, o: Io, f: impl Fn(u64, u64) -> u64) -> Io {
        Io {
            reads: f(self.reads, o.reads),
            writes: f(self.writes, o.writes),
            flushes: f(self.flushes, o.flushes),
            read_bytes: f(self.read_bytes, o.read_bytes),
            write_bytes: f(self.write_bytes, o.write_bytes),
            read_ns: f(self.read_ns, o.read_ns),
            write_ns: f(self.write_ns, o.write_ns),
            flush_ns: f(self.flush_ns, o.flush_ns),
        }
    }

    pub fn since(self, before: Io) -> Io {
        self.zip(before, |a, b| a - b)
    }

    pub fn plus(self, o: Io) -> Io {
        self.zip(o, |a, b| a + b)
    }

    pub fn ns(&self) -> u64 {
        self.read_ns + self.write_ns + self.flush_ns
    }
}

pub type Tally = Rc<Cell<Io>>;

/// The calls on the log and on the pages of one device. A flush is one of the device, and is counted with the log's.
#[derive(Clone, Default)]
pub struct Tallies {
    pub log: Tally,
    pub pages: Tally,
}

pub struct Counted<D> {
    dev: D,
    /// The first block of the pages.
    split: u64,
    tallies: Tallies,
}

impl<D> Counted<D> {
    /// `log`: how many blocks the log has; it begins at block 1 (docs/db/pager/interface.md).
    pub fn new(dev: D, log: u64) -> (Self, Tallies) {
        let tallies = Tallies::default();
        (Counted { dev, split: 1 + log, tallies: tallies.clone() }, tallies)
    }

    fn add<R>(&self, b: u64, start: Instant, r: R, f: impl Fn(&mut Io, u64)) -> R {
        let t = if b < self.split { &self.tallies.log } else { &self.tallies.pages };
        let mut io = t.get();
        f(&mut io, start.elapsed().as_nanos() as u64);
        t.set(io);
        r
    }
}

impl<D: Disk> Disk for Counted<D> {
    fn blocks(&self) -> u64 {
        self.dev.blocks()
    }

    fn read(&self, b: u64) -> Result<Vec<u8>, IoError> {
        let t = Instant::now();
        let r = self.dev.read(b);
        self.add(b, t, r, |io, ns| {
            io.reads += 1;
            io.read_bytes += BLOCK as u64;
            io.read_ns += ns;
        })
    }

    fn write(&mut self, b: u64, data: &[u8]) -> Result<(), IoError> {
        let t = Instant::now();
        let r = self.dev.write(b, data);
        self.add(b, t, r, |io, ns| {
            io.writes += 1;
            io.write_bytes += BLOCK as u64;
            io.write_ns += ns;
        })
    }

    fn flush(&mut self) -> Result<(), IoError> {
        let t = Instant::now();
        let r = self.dev.flush();
        slower();
        self.add(0, t, r, |io, ns| {
            io.flushes += 1;
            io.flush_ns += ns;
        })
    }
}
