//! Reads statements from standard input, one to a line, runs them on a `RefMap`, and prints each result on one line.
use db_query::change::DbErr;
use db_query::exec::{Out, Session};
use db_query::refmap::RefMap;
use db_query::val::Val;
use std::io::BufRead;

fn main() {
    let mut s = Session::empty(RefMap::new());
    for line in std::io::stdin().lock().lines() {
        let line = line.expect("standard input");
        println!("{}", show(s.run(line.as_bytes(), &Vec::new())));
    }
}

fn show(r: Result<Out, DbErr<()>>) -> String {
    match r {
        Ok(Out::Done) => "done".into(),
        Ok(Out::Count(n)) => format!("count {n}"),
        Ok(Out::Rows(_, rows) | Out::Returned(_, rows)) => {
            let rows: Vec<String> = rows
                .iter()
                .map(|r| {
                    let vals: Vec<String> = r
                        .iter()
                        .map(|v| match v {
                            Val::Null => "null".into(),
                            Val::Bool(b) => b.to_string(),
                            Val::Int(i) => i.to_string(),
                            Val::Text(t) => format!("'{}'", String::from_utf8_lossy(t)),
                        })
                        .collect();
                    vals.join(",")
                })
                .collect();
            format!("rows {}", rows.join(";"))
        }
        Err(DbErr::Sql(e)) => format!("error {}", name(e)),
        Err(DbErr::Store(())) => "store failed".into(),
    }
}

fn name(e: db_query::sem::SqlErr) -> &'static str {
    use db_query::sem::SqlErr::*;
    match e {
        Syntax => "Syntax",
        NoSuchTable => "NoSuchTable",
        TableExists => "TableExists",
        IndexExists => "IndexExists",
        NoSuchIndex => "NoSuchIndex",
        DuplicateTable => "DuplicateTable",
        NoSuchColumn => "NoSuchColumn",
        AmbiguousColumn => "AmbiguousColumn",
        DuplicateColumn => "DuplicateColumn",
        PrimaryKey => "PrimaryKey",
        TooMany => "TooMany",
        WrongType => "WrongType",
        BadText => "BadText",
        WrongCount => "WrongCount",
        NoSuchParam => "NoSuchParam",
        OutOfRange => "OutOfRange",
        DivisionByZero => "DivisionByZero",
        NotNull => "NotNull",
        Check => "Check",
        ForeignKey => "ForeignKey",
        Unique => "Unique",
        Aggregate => "Aggregate",
        NotGrouped => "NotGrouped",
        TxnControl => "TxnControl",
    }
}
