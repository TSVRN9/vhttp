//! A device that counts what is asked of it and how long that takes.
use db_disk::disk::{Disk, IoError, BLOCK};
use std::cell::Cell;
use std::rc::Rc;
use std::time::Instant;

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

pub struct Counted<D> {
    dev: D,
    tally: Tally,
}

impl<D> Counted<D> {
    pub fn new(dev: D) -> (Self, Tally) {
        let tally = Tally::default();
        (Counted { dev, tally: tally.clone() }, tally)
    }

    fn add<R>(&self, start: Instant, r: R, f: impl Fn(&mut Io, u64)) -> R {
        let mut io = self.tally.get();
        f(&mut io, start.elapsed().as_nanos() as u64);
        self.tally.set(io);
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
        self.add(t, r, |io, ns| {
            io.reads += 1;
            io.read_bytes += BLOCK as u64;
            io.read_ns += ns;
        })
    }

    fn write(&mut self, b: u64, data: &[u8]) -> Result<(), IoError> {
        let t = Instant::now();
        let r = self.dev.write(b, data);
        self.add(t, r, |io, ns| {
            io.writes += 1;
            io.write_bytes += BLOCK as u64;
            io.write_ns += ns;
        })
    }

    fn flush(&mut self) -> Result<(), IoError> {
        let t = Instant::now();
        let r = self.dev.flush();
        self.add(t, r, |io, ns| {
            io.flushes += 1;
            io.flush_ns += ns;
        })
    }
}
