//! The load of the benchmark alone, for a profiler, and then transactions of 100 UPDATEs: `prof_sql DIR ROWS [TRANSACTIONS]`.
use db_disk_file::FileDisk;
use dbkv::session::Sql;
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let p = std::path::PathBuf::from(&a[1]).join("prof.db");
    let _ = std::fs::remove_file(&p);
    let mut db = Sql::create(FileDisk::create(&p, 20_000).unwrap(), 2000).ok().unwrap();
    let c = db.connect();
    let n: u64 = a[2].parse().unwrap();
    let mut run = |t: String| db.run(c, t.as_bytes(), &vec![]).map(|_| ()).unwrap_or_else(|_| panic!("{t}"));
    run("CREATE TABLE t (id INTEGER PRIMARY KEY, k INTEGER, v TEXT)".into());
    run("CREATE INDEX tk ON t (k)".into());
    let t0 = std::time::Instant::now();
    for f in (0..n).step_by(1000) {
        run("BEGIN".into());
        for i in f..f + 1000 {
            run(format!("INSERT INTO t VALUES ({i}, {}, '{}')", i * 7919 % n, "x".repeat(100)));
        }
        run("COMMIT".into());
    }
    println!("{:.1} us a row", t0.elapsed().as_secs_f64() * 1e6 / n as f64);
    let m: u64 = a.get(3).map_or(0, |x| x.parse().unwrap());
    let t0 = std::time::Instant::now();
    for i in 0..m {
        run("BEGIN".into());
        for j in 0..100 {
            run(format!("UPDATE t SET k = {} WHERE id = {}", i * 100 + j, (i * 100 + j) * 7919 % n));
        }
        run("COMMIT".into());
    }
    if m > 0 {
        println!("{:.1} us an update", t0.elapsed().as_secs_f64() * 1e4 / m as f64);
    }
}
