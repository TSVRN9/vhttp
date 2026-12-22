//! Names and locks: how a database's file is made, opened and replaced while other processes do the same, and what a crash leaves. All the calls of the system that matter
//! here are in `Fs`, so that `model.rs` can run this very code on a file system of its own, in every order of the calls of several processes, with a crash between any two.
//!
//! The rules: a file under the temporary name is written, renamed or removed only by who has locked it and has seen after that that the name is still its own. A file under
//! any other name is whole. A database is used only by who has locked it, has seen after that that the name is still its own, and has made the name durable.
use std::io::{self, ErrorKind};
use std::path::{Path, PathBuf};

pub type Number = (u64, u64);

/// What the system does. `Path`s are names, not what links under them lead to, but for `opens`.
pub trait Fs {
    /// An open file; its lock goes with the last `dup` of it.
    type H;

    /// The number of what has this name, and whether it is a regular file.
    fn stat(&self, p: &Path) -> io::Result<Option<(Number, bool)>>;

    /// `stat` of what `open` would open.
    fn opens(&self, p: &Path) -> io::Result<Option<(Number, bool)>>;

    fn open(&self, p: &Path, create: bool) -> io::Result<Self::H>;

    fn dup(&self, h: &Self::H) -> io::Result<Self::H>;

    /// `WouldBlock`: another has it.
    fn lock(&self, h: &Self::H) -> io::Result<()>;

    /// The number of the open file, and how many names it has.
    fn links(&self, h: &Self::H) -> io::Result<(Number, u64)>;

    /// Makes it `blocks` blocks of zeros, durably.
    fn zero(&self, h: &Self::H, blocks: u64) -> io::Result<()>;

    fn link(&self, from: &Path, to: &Path) -> io::Result<()>;

    fn rename(&self, from: &Path, to: &Path) -> io::Result<()>;

    fn unlink(&self, p: &Path) -> io::Result<()>;

    /// Makes the names in the directory of `p` durable, and if `p` is a link, in that of the file it leads to.
    fn sync_dir(&self, p: &Path) -> io::Result<()>;
}

pub fn moved() -> io::Error {
    io::Error::other("another file has the name now")
}

fn not_a_file() -> io::Error {
    io::Error::new(ErrorKind::InvalidInput, "not a regular file")
}

/// The new file's name until it is whole. A file of this name is nobody's but a creation's, and is written over.
pub fn draft_name(p: &Path) -> PathBuf {
    let mut s = p.as_os_str().to_owned();
    s.push("-unfinished");
    s.into()
}

pub fn has_name<F: Fs>(fs: &F, h: &F::H, p: &Path) -> io::Result<bool> {
    let n = fs.links(h)?.0;
    Ok(fs.stat(p)?.is_some_and(|s| s.0 == n))
}

/// Takes the name away if it is this file's, which must be locked: under a temporary name nobody else changes that meanwhile.
fn unname<F: Fs>(fs: &F, h: &F::H, p: &Path) -> io::Result<()> {
    if has_name(fs, h, p)? { fs.unlink(p) } else { Ok(()) }
}

/// Opens the file `p` and locks it.
pub fn open<F: Fs>(fs: &F, p: &Path) -> io::Result<F::H> {
    // a pipe would wait for ever for its other end
    if fs.opens(p)?.is_some_and(|s| !s.1) {
        return Err(not_a_file());
    }
    let h = fs.open(p, false)?;
    fs.lock(&h)?;
    // it may have been replaced before it was locked
    let n = fs.links(&h)?.0;
    if fs.opens(p)?.is_none_or(|s| s.0 != n) {
        return Err(moved());
    }
    // who gave it this name may have died before that was durable, and what is committed from here on must not go with the name
    fs.sync_dir(p)?;
    Ok(h)
}

/// A `publish` cut short may have left the file `p`, which is locked, its temporary name too; that goes, or the next draft would find it in use.
pub fn tidy<F: Fs>(fs: &F, h: &F::H, p: &Path) -> io::Result<()> {
    // both must be names of the file itself: were `p` a link to the other, that would be the only one
    if has_name(fs, h, p)? { unname(fs, h, &draft_name(p)) } else { Ok(()) }
}

/// Gives a finished file the name `to`, durably; fails if `to` exists. After a crash `to` is the whole file or is not there.
pub fn publish<F: Fs>(fs: &F, from: &Path, to: &Path) -> io::Result<()> {
    fs.link(from, to)?;
    fs.sync_dir(to)?;
    fs.unlink(from)?;
    fs.sync_dir(from)
}

pub fn replace<F: Fs>(fs: &F, from: &Path, to: &Path) -> io::Result<()> {
    fs.rename(from, to)?;
    fs.sync_dir(to)
}

/// After a `replace` that failed: whether `h`, the new file, has the name `p`, and then for good. An `Err` leaves that open.
pub fn settle<F: Fs>(fs: &F, h: &F::H, p: &Path) -> io::Result<bool> {
    if !has_name(fs, h, p)? {
        return Ok(false);
    }
    fs.sync_dir(p)?;
    Ok(true)
}

/// A file being made: under a temporary name until `publish` or `replace`, and gone if neither comes. `F` is `Copy`: it is a way to the system, not a state.
pub struct Draft<F: Fs + Copy> {
    fs: F,
    lock: F::H,
    new: PathBuf,
    path: PathBuf,
}

impl<F: Fs + Copy> Draft<F> {
    /// The file that is to be `path`, with zeros, and its handle. What a creation that was cut short left is used again. `WouldBlock`: somebody is making one now.
    pub fn new(fs: F, path: &Path, blocks: u64) -> io::Result<(Self, F::H)> {
        let new = draft_name(path);
        loop {
            if fs.stat(&new)?.is_some_and(|s| !s.1) {
                return Err(not_a_file());
            }
            let h = fs.open(&new, true)?;
            fs.lock(&h)?;
            // it may have lost the name before it was locked
            if !has_name(&fs, &h, &new)? {
                continue;
            }
            if fs.links(&h)?.1 != 1 {
                // a `publish` that was cut short: the file has its other name already, and is whole
                fs.unlink(&new)?;
                continue;
            }
            // from here on the drop takes the name away if anything fails
            let d = Draft { fs, lock: h, new, path: path.into() };
            let h = fs.dup(&d.lock)?;
            // it may have had another name that was removed a moment ago, and that a power cut brings back: not with zeros
            fs.sync_dir(&d.new)?;
            fs.zero(&h, blocks)?;
            return Ok((d, h));
        }
    }

    pub fn temporary(&self) -> &Path {
        &self.new
    }

    /// It is whole and durable, and gets its name, which no file has yet.
    pub fn publish(self) -> io::Result<()> {
        publish(&self.fs, &self.new, &self.path)
    }

    /// It is whole and durable, and takes the place of the file that has its name, if that is still `old`, which is locked. Nobody keeps a program that knows nothing of these rules from moving files between that look and the change.
    pub fn replace(self, old: &F::H) -> io::Result<()> {
        if !has_name(&self.fs, old, &self.path)? {
            return Err(moved());
        }
        replace(&self.fs, &self.new, &self.path)
    }
}

impl<F: Fs + Copy> Drop for Draft<F> {
    fn drop(&mut self) {
        // after `publish` or `replace`, also one that failed at its end, the name may be another's
        let _ = unname(&self.fs, &self.lock, &self.new);
    }
}
