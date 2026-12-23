//! What Verus does not see: a list of rows that is a plain `Vec` and not a `pile::Pile`, whose entries nobody counts. This finds
//! each one in the sources, so a new one is either a `Pile` or a line here with its reason.
//! (`values::Values` is a list of values, not of rows: made from a pile, whose places `exec::execute_on` keeps as long as it.)
use std::fs;
use std::path::Path;

/// Types whose number grows with the data.
const DATA: [&str; 5] = ["Vec<Row>", "Vec<Vec<Value>>", "Vec<(Vec<u8>, Vec<u8>)>", "Vec<Pile<", "Vec<(Row"];

/// Owned lists of them that are not piles: the file, what the line starts with, why.
const LISTED: [(&str, &str, &str); 13] = [
    ("exec.rs", "Rows(Vec<Vec<u8>>, Vec<Row>),", "the result, the caller's: `Pile::hand_over`, still counted at the end"),
    ("exec.rs", "Returned(Vec<Vec<u8>>, Vec<Row>),", "the result, the caller's: `Pile::hand_over`, still counted at the end"),
    ("pile.rs", "", "the pile itself"),
    ("cursor.rs", "rows: Vec<(Vec<u8>, Vec<u8>)>,", "one batch, at most `cursor::LARGEST` entries whatever the data"),
    ("cursor.rs", "fn reversed(v: Vec<(Vec<u8>, Vec<u8>)>)", "the same batch, turned"),
    ("cursor.rs", "let mut r: Vec<(Vec<u8>, Vec<u8>)>", "the same batch, turned"),
    ("map.rs", "pub rows: Vec<(Vec<u8>, Vec<u8>)>,", "the same batch, as the map gives it"),
    ("refmap.rs", "", "a map for the tests, not part of a statement"),
    ("entries.rs", "pub fn row_spots_exec(", "the entries of one row, one for each index"),
    ("entries.rs", "let mut out: Vec<(Vec<u8>, Vec<u8>)>", "the same"),
    ("inplace.rs", "Vec<(Vec<u8>, Vec<u8>)>,", "the same"),
    ("inplace.rs", "let mut x: Vec<(Vec<u8>, Vec<u8>)>", "the same"),
    ("inplace.rs", "let mut y: Vec<(Vec<u8>, Vec<u8>)>", "the same"),
];

/// Places where a `Vec` is made without its type on the line: the file and what the line starts with.
const UNTYPED: [(&str, &str, &str); 15] = [
    ("pile.rs", "", "the pile itself"),
    ("refmap.rs", "", "a map for the tests"),
    ("bind.rs", "let r = From { tables: Vec::new()", "the tables of FROM"),
    ("bind.rs", "let mut l = OutList {", "the SELECT list"),
    ("query.rs", "Ending { group: None, last: Stage {", "the SELECT list"),
    ("each.rs", "steps: Vec::new(),", "no other table"),
    ("each.rs", "desc: Vec::new(),", "no ORDER BY"),
    ("each.rs", "tys: Vec::new(),", "no types: nobody asks"),
    ("each.rs", "names: Vec::new(),", "the same"),
    ("query.rs", "let y = x.split_off(k);", "a part of one row"),
    ("cursor.rs", "let r = Cursor {", "one batch"),
    ("ixscan.rs", "Ok(Vec::new())", "the bytes of an entry"),
    ("entries.rs", "Vec::new()", "the bytes of an entry"),
    ("store.rs", "_ => Vec::new(),", "the bytes of an entry"),
    ("links.rs", "_ => Vec::new(),", "a name in the schema"),
];

fn listed(list: &[(&str, &str, &str)], file: &str, line: &str) -> bool {
    list.iter().any(|(f, l, _)| *f == file && line.starts_with(l))
}

/// The type `t` stands in `line` somewhere other than behind a reference.
fn owned(line: &str, t: &str) -> bool {
    line.match_indices(t).any(|(i, _)| {
        let before = line[..i].trim_end();
        let before = before.strip_suffix("mut").unwrap_or(before).trim_end();
        let before = match before.rfind(' ') {
            Some(k) if before[k..].trim().starts_with("&'") => "&",
            _ => before,
        };
        !before.ends_with('&') && !before.ends_with("&'a")
    })
}

fn lines() -> Vec<(String, usize, String)> {
    let mut out = Vec::new();
    for e in fs::read_dir(Path::new(env!("CARGO_MANIFEST_DIR")).join("src")).unwrap() {
        let p = e.unwrap().path();
        let name = p.file_name().unwrap().to_str().unwrap().to_string();
        for (i, l) in fs::read_to_string(&p).unwrap().lines().enumerate() {
            let l = l.split("//").next().unwrap().trim();
            // a specification makes no list
            if !l.is_empty() && !l.contains("spec fn") && !l.starts_with("proof fn") && !l.starts_with("pub proof fn") {
                out.push((name.clone(), i + 1, l.to_string()));
            }
        }
    }
    out
}

/// The modules that read a statement or keep a schema: their lists are as long as the text or the schema.
const TEXT: [&str; 12] =
    ["fold.rs", "lex.rs", "parse_expr.rs", "parse_stmt.rs", "text.rs", "syn.rs", "schema.rs", "codec.rs", "ast.rs", "grammar.rs", "slots.rs", "val.rs"];

#[test]
fn a_list_of_rows_is_a_pile() {
    assert!(owned("let mut v: Vec<Row> = Vec::new();", DATA[0]) && owned("fn f(a: &Vec<u8>) -> Vec<Row>", DATA[0]));
    assert!(!owned("fn f(a: &Vec<Row>, b: &mut Vec<Row>, c: &'a Vec<Row>)", DATA[0]));
    let bad: Vec<String> = lines()
        .iter()
        .filter(|(f, _, l)| DATA.iter().any(|t| owned(l, t)) && !listed(&LISTED, f, l))
        .map(|(f, i, l)| format!("{f}:{i}: {l}"))
        .collect();
    assert!(bad.is_empty(), "not a Pile, and not listed:\n{}", bad.join("\n"));
}

#[test]
fn a_new_list_says_its_type() {
    let bad: Vec<String> = lines()
        .iter()
        .filter(|(f, _, l)| {
            let made = ["Vec::new()", "Vec::with_capacity(", "vec![", ".split_off(", ".to_vec()", ".collect()"].iter().any(|w| l.contains(w));
            let typed = l.starts_with("let ") && l.split('=').next().unwrap().contains(": ");
            made && !typed && !TEXT.contains(&f.as_str()) && !listed(&UNTYPED, f, l)
        })
        .map(|(f, i, l)| format!("{f}:{i}: {l}"))
        .collect();
    assert!(bad.is_empty(), "say the type, or list it:\n{}", bad.join("\n"));
}

/// The lists above are not longer than needed.
#[test]
fn the_exceptions_are_there() {
    let all = lines();
    for (f, l, why) in LISTED.iter().chain(UNTYPED.iter()) {
        assert!(!why.is_empty() && all.iter().any(|(g, _, m)| g == f && m.starts_with(l)), "{f}: {l}");
    }
}
