//! A file that was closed is free, whatever processes the program starts meanwhile. Each of them has a copy of every descriptor until it runs its
//! program, and with it the lock, if closing were all that gives it back.
use db_disk_file::FileDisk;
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicBool, Ordering::SeqCst};

#[test]
fn a_child_does_not_keep_the_lock() {
    let p = std::env::temp_dir().join(format!("db-children-{}", std::process::id()));
    let _ = std::fs::remove_file(&p);
    drop(FileDisk::create(&p, 4).unwrap());
    let done = AtomicBool::new(false);
    let bad = std::thread::scope(|s| {
        for _ in 0..2 {
            s.spawn(|| {
                while !done.load(SeqCst) {
                    let _ = Command::new("true").current_dir("/").stdout(Stdio::null()).env("A", "B").spawn().and_then(|mut c| c.wait());
                }
            });
        }
        let bad = (0..3000).filter(|_| FileDisk::open(&p).is_err()).count();
        done.store(true, SeqCst);
        bad
    });
    let _ = std::fs::remove_file(&p);
    assert_eq!(bad, 0);
}
