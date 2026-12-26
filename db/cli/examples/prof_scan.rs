//! One query over a table of the benchmark's kind, again and again, for a profiler: `prof_scan DIR ROWS TIMES [SQL]`.
use db_disk_file::FileDisk;
use dbkv::session::Sql;
fn main() {
    let a: Vec<String> = std::env::args().collect();
    let p = std::path::PathBuf::from(&a[1]).join("prof-scan.db");
    let _ = std::fs::remove_file(&p);
    let mut db = Sql::create(FileDisk::create(&p, 20_000).unwrap(), 2000).ok().unwrap();
    let c = db.connect();
    let (n, times): (u64, u32) = (a[2].parse().unwrap(), a[3].parse().unwrap());
    let sql = a.get(4).map_or("SELECT COUNT(*), SUM(k) FROM t", |x| x);
    let mut run = |t: &str| db.run(c, t.as_bytes(), &vec![]).map(|_| ()).unwrap_or_else(|_| panic!("{t}"));
    run("CREATE TABLE t (id INTEGER PRIMARY KEY, k INTEGER, v TEXT)");
    for f in (0..n).step_by(1000) {
        run("BEGIN");
        for i in f..(f + 1000).min(n) {
            run(&format!("INSERT INTO t VALUES ({i}, {}, '{}')", i * 7919 % n, "x".repeat(100)));
        }
        run("COMMIT");
    }
    run(sql);
    let t0 = std::time::Instant::now();
    for _ in 0..times {
        run(sql);
    }
    println!("{:.0} ns a row", t0.elapsed().as_secs_f64() * 1e9 / n as f64 / times.max(1) as f64);
    let _ = std::fs::remove_file(&p);
}
