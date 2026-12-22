//! Write-back that really fails, under `Held`: ext2 on a loop device whose backing file has holes on a full tmpfs. Needs root, losetup, mkfs.ext2, filefrag, fallocate. Run alone.
use db_disk::disk::{Disk, BLOCK};
use db_disk_file::FileDisk;
use std::path::PathBuf;
use std::process::Command;

fn sh(c: &str) -> String {
    let o = Command::new("sh").arg("-c").arg(c).output().unwrap();
    assert!(o.status.success(), "{c}: {}", String::from_utf8_lossy(&o.stderr));
    String::from_utf8_lossy(&o.stdout).trim().into()
}
struct Rig { dir: String, dev: String }
impl Rig {
    fn new(name: &str) -> Rig {
        let dir = std::env::temp_dir().join(format!("writeback-{name}-{}", std::process::id())).display().to_string();
        sh(&format!("mkdir -p {dir}/back {dir}/fs && mount -t tmpfs -o size=8m tmpfs {dir}/back && truncate -s 32m {dir}/back/img && mkfs.ext2 -q -b 4096 {dir}/back/img"));
        let dev = sh(&format!("losetup -f --show {dir}/back/img"));
        let r = Rig { dir, dev };
        sh(&format!("mount -t ext2 {} {}/fs", r.dev, r.dir));
        r
    }
    fn file(&self) -> PathBuf { format!("{}/fs/a.db", self.dir).into() }
    /// From now on block `b` of the file cannot be written on the drive, which has zeros there.
    fn spoil(&self, b: u64) {
        sh("sync");
        let out = sh(&format!("filefrag -v -b4096 {}", self.file().display()));
        let at = out.lines().find_map(|l| {
            let f: Vec<u64> = l.split(|c: char| !c.is_ascii_digit()).filter(|x| !x.is_empty()).map_while(|x| x.parse().ok()).collect();
            (l.contains("..") && f.len() >= 5 && f[1] <= b && b <= f[2]).then(|| f[3] + b - f[1])
        }).unwrap();
        sh(&format!("fallocate -p -o {} -l 4096 {}/back/img; dd if=/dev/zero of={}/back/fill bs=4096 2>/dev/null; true", at * 4096, self.dir, self.dir));
    }
}
impl Drop for Rig {
    fn drop(&mut self) {
        let _ = Command::new("sh").arg("-c").arg(format!("umount -l {0}/fs; losetup -d {1}; umount -l {0}/back; rm -rf {0}", self.dir, self.dev)).status();
    }
}

/// `grow` syncs the pages of the open `FileDisk` too, and meets the failure first: that one must hear of it all the same.
#[test]
#[ignore]
fn a_growth_meets_the_failure_first() {
    let r = Rig::new("a");
    let p = r.file();
    drop(FileDisk::create(&p, 40).unwrap());
    let mut d = FileDisk::open(&p).unwrap();
    let held = d.hold(&p).unwrap();
    r.spoil(12);
    d.write(12, &[7; BLOCK]).unwrap();
    let g = held.grow(40);
    println!("growth: {g:?}");
    assert!(g.is_err());
    assert!(d.flush().is_err(), "the flush vouches for a block that is lost");
    assert!(held.open().is_err());
    drop(d);
    let d = held.open().or_else(|e| { println!("first open: {e}"); held.open() }).unwrap();
    assert!(d.read(12).is_err() || d.read(12).unwrap() == vec![0; BLOCK], "the cache speaks, not the drive");
}

/// The flush fails, the file is opened again on the same descriptor, and a second failure is told too.
#[test]
#[ignore]
fn opened_again_after_a_failure() {
    let r = Rig::new("b");
    let p = r.file();
    drop(FileDisk::create(&p, 40).unwrap());
    let mut d = FileDisk::open(&p).unwrap();
    let held = d.hold(&p).unwrap();
    r.spoil(12);
    for _ in 0..3 {
        d.write(12, &[7; BLOCK]).unwrap();
        assert!(d.flush().is_err());
        drop(d);
        d = held.open().unwrap();
        assert!(d.read(12).is_err() || d.read(12).unwrap() == vec![0; BLOCK], "the cache speaks, not the drive");
    }
}

/// The kernel writes by itself, and the `FileDisk` is dropped before it asked.
#[test]
#[ignore]
fn dropped_before_it_heard() {
    let r = Rig::new("c");
    let p = r.file();
    drop(FileDisk::create(&p, 40).unwrap());
    let mut d = FileDisk::open(&p).unwrap();
    let held = d.hold(&p).unwrap();
    r.spoil(12);
    d.write(12, &[7; BLOCK]).unwrap();
    let _ = Command::new("sync").status();
    drop(d);
    let a = held.open();
    println!("first open: {:?}", a.as_ref().err());
    let d = match a { Ok(d) => d, Err(_) => held.open().unwrap() };
    assert!(d.read(12).is_err() || d.read(12).unwrap() == vec![0; BLOCK], "the cache speaks, not the drive");
}
