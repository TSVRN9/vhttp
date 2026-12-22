use db_disk_file::FileDisk;
use dbkv::api::Database;
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let p = std::path::PathBuf::from(&a[1]).join("prof.db");
    let _ = std::fs::remove_file(&p);
    let mut db = Database::create(FileDisk::create(&p, 20_000).unwrap(), 2000).ok().unwrap();
    let n: u64 = a[3].parse().unwrap();
    let per: u64 = a[2].parse().unwrap();
    let t0 = std::time::Instant::now();
    for f in (0..n).step_by(per as usize) {
        let t = db.begin().unwrap();
        for i in f..f + per { db.put(t, format!("key{:013}", i * 7919 % n).as_bytes(), &[7; 100]).unwrap(); }
        db.commit(t).unwrap();
    }
    println!("{:.1} us a put", t0.elapsed().as_secs_f64() * 1e6 / n as f64);
}
