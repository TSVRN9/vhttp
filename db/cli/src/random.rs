//! Random SQL, each statement in two spellings: ours, and what asks SQLite for the same. Where the two languages differ by design
//! (docs/db/query/semantics.md, "Decisions") the second spells our meaning out, or the statement says what may differ.
use crate::shell::first;
use crate::sim::Rng;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Ty {
    Int,
    Text,
    Bool,
}
use Ty::{Bool, Int, Text};

struct Table {
    name: &'static str,
    cols: &'static [(&'static str, Ty, bool)],
    /// Column numbers.
    key: &'static [usize],
}

/// Name, type, NOT NULL.
pub const TABLES: usize = 4;
const T: [Table; TABLES] = [
    Table { name: "t0", cols: &[("a", Int, true), ("b", Int, false), ("c", Text, false)], key: &[0] },
    Table { name: "t1", cols: &[("a", Int, true), ("b", Text, true), ("c", Int, false), ("d", Bool, false)], key: &[1, 0] },
    Table { name: "t2", cols: &[("k", Text, true), ("v", Int, true), ("w", Text, false)], key: &[0] },
    Table { name: "t3", cols: &[("p", Bool, true), ("q", Int, true)], key: &[0, 1] },
];

pub fn table_name(i: usize) -> &'static str {
    T[i].name
}

/// What a run may contain beyond the ordinary.
#[derive(Clone, Copy, Debug, Default)]
pub struct Profile {
    /// Integers near the ends of 64 bits, so that arithmetic can overflow.
    pub big: bool,
    /// Texts of thousands of bytes, also in keys.
    pub long: bool,
}

#[derive(Clone, Debug)]
pub struct Stmt {
    pub ours: String,
    /// Run in order; the last that is not a clean-up gives the answer.
    pub lite: Vec<String>,
    /// Which of `lite` answers.
    pub answer: usize,
    /// Divides by something that may be 0: an error here, NULL there.
    pub divides: bool,
    pub changes: bool,
    /// Somebody's typing error in it: most are no statements any more.
    pub garbled: bool,
}

/// `a = b < c` and the like: `=` and `<` bind alike here, `<` tighter in SQLite (F3).
pub fn chained(sql: &str) -> bool {
    let mut n = 0;
    sql.replace(['(', ')', ','], " , ").split_whitespace().any(|w| {
        match w {
            "=" | "<>" | "!=" | "<" | "<=" | ">" | ">=" | "IS" => n += 1,
            // a closed parenthesis goes on with the comparison before it
            "AND" | "OR" | "WHERE" | "ON" | "SELECT" | "SET" | "HAVING" => n = 0,
            _ => (),
        }
        n > 1
    })
}

pub struct Gen {
    pub rng: Rng,
    pub profile: Profile,
    divides: bool,
}

/// The columns an expression can use, as written, with their types.
type Scope = Vec<(String, Ty)>;

fn columns(t: &Table, prefix: &str) -> Scope {
    t.cols.iter().map(|c| (format!("{prefix}{}", c.0), c.1)).collect()
}

fn key_of(t: &Table, prefix: &str) -> Vec<String> {
    t.key.iter().map(|&i| format!("{prefix}{}", t.cols[i].0)).collect()
}

impl Gen {
    pub fn new(seed: u64, profile: Profile) -> Gen {
        Gen { rng: Rng::new(seed), profile, divides: false }
    }

    fn col(&mut self, s: &Scope, ty: Ty) -> Option<String> {
        let c: Vec<&String> = s.iter().filter(|c| c.1 == ty).map(|c| &c.0).collect();
        if c.is_empty() { None } else { Some((*self.rng.pick(&c)).clone()) }
    }

    fn int(&mut self) -> String {
        if self.profile.big && self.rng.one_in(6) {
            return self.rng.pick(&["9223372036854775807", "- 9223372036854775807", "4611686018427387904", "3037000500"]).to_string();
        }
        match self.rng.below(4) {
            0 => self.rng.below(4).to_string(),
            1 => format!("- {}", self.rng.below(50)),
            _ => self.rng.below(300).to_string(),
        }
    }

    fn text(&mut self) -> String {
        const PARTS: [&str; 12] = ["a", "b", "ab", "x;y", "it''s", "-- no", " ", "\n", "é", "\"", "Z", "%"];
        let n = self.rng.below(4);
        let mut s: String = (0..n).map(|_| *self.rng.pick(&PARTS)).collect();
        if self.rng.one_in(6) {
            let most = if self.profile.long && self.rng.one_in(2) { 6000 } else { 150 };
            s += &"lorem ".repeat(self.rng.below(most / 6) as usize);
        }
        format!("'{s}'")
    }

    fn num(&mut self, s: &Scope, depth: u32) -> String {
        let k = self.rng.below(if depth == 0 { 3 } else { 9 });
        match k {
            0 => self.int(),
            1 | 2 => self.col(s, Int).unwrap_or_else(|| "7".into()),
            3 => format!("({})", self.num(s, depth - 1)),
            4 => format!("- {}", self.num(s, depth - 1)),
            5 => {
                let op = *self.rng.pick(&["/", "%"]);
                if self.rng.one_in(3) {
                    self.divides = true;
                    format!("{} {op} ({})", self.num(s, depth - 1), self.num(s, depth - 1))
                } else {
                    format!("{} {op} {}", self.num(s, depth - 1), 2 + self.rng.below(5))
                }
            }
            _ => format!("{} {} {}", self.num(s, depth - 1), self.rng.pick(&["+", "-", "*"]), self.num(s, depth - 1)),
        }
    }

    fn str(&mut self, s: &Scope) -> String {
        match self.col(s, Text) {
            Some(c) if self.rng.below(3) > 0 => c,
            _ => self.text(),
        }
    }

    fn cond(&mut self, s: &Scope, depth: u32) -> String {
        let cmp = *self.rng.pick(&["=", "=", "<>", "!=", "<", "<=", ">", ">="]);
        match self.rng.below(if depth == 0 { 7 } else { 13 }) {
            // what narrows a scan
            0..=2 => match s[self.rng.below(s.len() as u64) as usize].clone() {
                (c, Int) => format!("{c} {cmp} {}", self.int()),
                (c, Text) => format!("{c} {cmp} {}", self.text()),
                (c, Bool) => format!("{c} {cmp} {}", self.rng.pick(&["TRUE", "FALSE"])),
            },
            3 => format!("{} {cmp} {}", self.num(s, 1), self.num(s, 1)),
            4 => format!("{} {cmp} {}", self.str(s), self.str(s)),
            5 => {
                let c = self.rng.below(s.len() as u64) as usize;
                format!("{} IS {}NULL", s[c].0, self.rng.pick(&["", "NOT "]))
            }
            6 => self.col(s, Bool).unwrap_or_else(|| "TRUE".into()),
            7 => format!("NOT {}", self.cond(s, depth - 1)),
            8 => format!("({})", self.cond(s, depth - 1)),
            9 => format!("({}) IS NOT NULL", self.cond(s, depth - 1)),
            10 => format!("{} OR {}", self.cond(s, depth - 1), self.cond(s, depth - 1)),
            _ => format!("{} AND {}", self.cond(s, depth - 1), self.cond(s, depth - 1)),
        }
    }

    fn filter(&mut self, s: &Scope) -> String {
        if self.rng.one_in(5) { String::new() } else { format!(" WHERE {}", self.cond(s, 2)) }
    }

    fn expr(&mut self, s: &Scope, ty: Ty, depth: u32) -> String {
        match ty {
            Int => self.num(s, depth),
            Text => self.str(s),
            Bool => match self.rng.below(3) {
                0 => "TRUE".into(),
                1 => "FALSE".into(),
                _ if s.is_empty() => "1 < 2".into(),
                _ => format!("({})", self.cond(s, 1)),
            },
        }
    }

    fn any(&mut self, s: &Scope) -> String {
        let ty = *self.rng.pick(&[Int, Int, Text, Bool]);
        self.expr(s, ty, 2)
    }

    fn limit(&mut self) -> String {
        if self.rng.below(3) > 0 {
            return String::new();
        }
        let off = if self.rng.one_in(2) { format!(" OFFSET {}", self.rng.below(5)) } else { String::new() };
        format!(" LIMIT {}{off}", self.rng.below(12))
    }

    /// An ORDER BY for us, and the one that says the same to SQLite: ties and unordered rows come in the order of `rest`.
    fn order(&mut self, by: &[String], rest: &[String]) -> (String, String) {
        let n = self.rng.below(3) as usize;
        let mut v: Vec<String> = Vec::new();
        for _ in 0..n.min(by.len()) {
            v.push(format!("{}{}", self.rng.pick(by), self.rng.pick(&["", " ASC", " DESC"])));
        }
        let say = |v: &[String]| if v.is_empty() { String::new() } else { format!(" ORDER BY {}", v.join(", ")) };
        let ours = say(&v);
        v.extend(rest.iter().cloned());
        (ours, say(&v))
    }

    fn select(&mut self) -> (String, String) {
        match self.rng.below(10) {
            0 => {
                let s = format!("SELECT {}, {}", self.any(&vec![]), self.any(&vec![]));
                (s.clone(), s)
            }
            1..=4 => {
                let t = self.rng.pick(&T);
                let s = columns(t, "");
                let items = if self.rng.one_in(2) { "*".into() } else { format!("{}, {} AS x", self.any(&s), self.any(&s)) };
                let q = format!("SELECT {items} FROM {}{}", t.name, self.filter(&s));
                let names: Vec<String> = s.iter().map(|c| c.0.clone()).collect();
                let ((o, l), lim) = (self.order(&names, &key_of(t, "")), self.limit());
                (format!("{q}{o}{lim}"), format!("{q}{l}{lim}"))
            }
            5 | 6 => {
                let n = 2 + self.rng.one_in(4) as usize;
                let (mut s, mut key, mut from) = (Scope::new(), Vec::new(), String::new());
                for alias in &["x.", "y.", "z."][..n] {
                    let t = self.rng.pick(&T);
                    s.extend(columns(t, alias));
                    key.extend(key_of(t, alias));
                    let named = format!("{} {}", t.name, &alias[..1]);
                    from += &if from.is_empty() {
                        named
                    } else if self.rng.one_in(3) {
                        format!(", {named}")
                    } else {
                        let on = if self.rng.one_in(3) { self.cond(&s, 1) } else { self.equal(&s, alias) };
                        format!(" JOIN {named} ON {on}")
                    };
                }
                let items = if self.rng.one_in(3) { "*".into() } else { format!("{}, {}", self.any(&s), self.any(&s)) };
                let q = format!("SELECT {items} FROM {from}{}", self.filter(&s));
                let names: Vec<String> = s.iter().map(|c| c.0.clone()).collect();
                let ((o, l), lim) = (self.order(&names, &key), self.limit());
                (format!("{q}{o}{lim}"), format!("{q}{l}{lim}"))
            }
            k => {
                let t = self.rng.pick(&T);
                let s = columns(t, "");
                let aggs: Vec<String> = (0..1 + self.rng.below(3)).map(|_| self.agg(&s)).collect();
                let filter = self.filter(&s);
                if k == 7 {
                    let q = format!("SELECT {} FROM {}{filter}", aggs.join(", "), t.name);
                    return (q.clone(), q);
                }
                let by: Vec<String> = s.iter().map(|c| c.0.clone()).filter(|_| self.rng.one_in(2)).take(2).collect();
                let by = if by.is_empty() { vec![s[0].0.clone()] } else { by };
                let having = if self.rng.one_in(2) { format!(" HAVING {} > {}", self.agg_int(&s), self.int()) } else { String::new() };
                let q = format!("SELECT {}, {} FROM {}{filter} GROUP BY {}{having}", by.join(", "), aggs.join(", "), t.name, by.join(", "));
                let mut keys = by.clone();
                keys.push("COUNT(*)".into());
                let ((o, l), lim) = (self.order(&keys, &by), self.limit());
                (format!("{q}{o}{lim}"), format!("{q}{l}{lim}"))
            }
        }
    }

    /// A column of the last table equal to one before it, of the same type.
    fn equal(&mut self, s: &Scope, last: &str) -> String {
        let (new, old): (Scope, Scope) = s.iter().cloned().partition(|c| c.0.starts_with(last));
        let pairs: Vec<String> =
            new.iter().flat_map(|n| old.iter().filter(|o| o.1 == n.1).map(move |o| format!("{} = {}", n.0, o.0))).collect();
        if pairs.is_empty() { "TRUE".into() } else { self.rng.pick(&pairs).clone() }
    }

    fn agg_int(&mut self, s: &Scope) -> String {
        match self.rng.below(3) {
            0 => "COUNT(*)".into(),
            1 => format!("SUM({})", self.num(s, 1)),
            _ => format!("MIN({})", self.num(s, 1)),
        }
    }

    fn agg(&mut self, s: &Scope) -> String {
        if self.rng.one_in(2) { self.agg_int(s) } else { format!("{}({})", self.rng.pick(&["COUNT", "MIN", "MAX"]), self.any(s)) }
    }

    fn insert(&mut self, t: &Table) -> String {
        let mut cols: Vec<usize> = (0..t.cols.len()).collect();
        let list = self.rng.one_in(3);
        if list {
            let (i, j) = (self.rng.below(cols.len() as u64) as usize, self.rng.below(cols.len() as u64) as usize);
            cols.swap(i, j);
            if self.rng.one_in(3) {
                cols.pop();
            }
        }
        let n = if self.rng.one_in(12) { 60 } else { 1 + self.rng.below(4) };
        let rows: Vec<String> = (0..n)
            .map(|_| {
                let v: Vec<String> = cols
                    .iter()
                    .map(|&c| match t.cols[c] {
                        (_, _, not_null) if self.rng.one_in(if not_null { 200 } else { 5 }) => "NULL".into(),
                        (_, ty, _) if n > 4 => self.expr(&vec![], ty, 0),
                        (_, ty, _) => self.expr(&vec![], ty, 1),
                    })
                    .collect();
                format!("({})", v.join(", "))
            })
            .collect();
        let names = if list { format!(" ({})", cols.iter().map(|&c| t.cols[c].0).collect::<Vec<_>>().join(", ")) } else { String::new() };
        format!("INSERT INTO {}{names} VALUES {}", t.name, rows.join(", "))
    }

    /// Uniqueness counts at the end of our UPDATE and row by row in SQLite's, so one that moves keys is there a DELETE and an INSERT.
    fn update(&mut self, t: &Table) -> (String, Vec<String>, usize) {
        let s = columns(t, "");
        let sets: Vec<Option<String>> = t
            .cols
            .iter()
            .map(|c| {
                self.rng.one_in(3).then(|| if !c.2 && self.rng.one_in(6) { "NULL".into() } else { self.expr(&s, c.1, 1) })
            })
            .collect();
        let sets = if sets.iter().all(Option::is_none) {
            let last = t.cols.len() - 1;
            let e = self.expr(&s, t.cols[last].1, 1);
            (0..=last).map(|i| (i == last).then(|| e.clone())).collect()
        } else {
            sets
        };
        let filter = self.filter(&s);
        let list: Vec<String> = sets.iter().zip(t.cols).filter_map(|(e, c)| e.as_ref().map(|e| format!("{} = {e}", c.0))).collect();
        let ours = format!("UPDATE {} SET {}{filter}", t.name, list.join(", "));
        if t.key.iter().all(|&k| sets[k].is_none()) {
            return (ours.clone(), vec![ours], 0);
        }
        let news: Vec<String> =
            sets.iter().zip(t.cols).enumerate().map(|(i, (e, c))| format!("{} AS n{i}", e.as_deref().unwrap_or(c.0))).collect();
        let lite = vec![
            format!("CREATE TEMP TABLE moved AS SELECT {} FROM {}{filter}", news.join(", "), t.name),
            format!("DELETE FROM {}{filter}", t.name),
            format!("INSERT INTO {} SELECT * FROM moved", t.name),
            "DROP TABLE temp.moved".into(),
        ];
        (ours, lite, 2)
    }

    pub fn create(i: usize) -> String {
        let t = &T[i];
        let cols: Vec<String> = t
            .cols
            .iter()
            .map(|c| {
                let ty = match c.1 {
                    Int => "INT",
                    Text => "TEXT",
                    Bool => "BOOLEAN",
                };
                format!("{} {ty}{}", c.0, if c.2 { " NOT NULL" } else { "" })
            })
            .collect();
        format!("CREATE TABLE {} ({}, PRIMARY KEY ({}))", t.name, cols.join(", "), key_of(t, "").join(", "))
    }

    /// The next statement; BEGIN, COMMIT and ROLLBACK are the caller's.
    pub fn next(&mut self) -> Stmt {
        self.divides = false;
        let i = self.rng.below(TABLES as u64) as usize;
        let t = &T[i];
        let one = |s: String| (s.clone(), vec![s], 0);
        let mut changes = true;
        let (ours, lite, answer) = match self.rng.below(100) {
            0..=2 => one(Self::create(i)),
            3 if self.rng.one_in(3) => one(format!("DROP TABLE {}", t.name)),
            3..=7 => {
                let mut cols: Vec<&str> = t.cols.iter().map(|c| c.0).filter(|_| self.rng.one_in(2)).collect();
                if cols.is_empty() {
                    cols.push(t.cols[1].0);
                }
                if self.rng.one_in(2) {
                    cols.reverse();
                }
                one(format!("CREATE INDEX {}_i{} ON {} ({})", t.name, self.rng.below(3), t.name, cols.join(", ")))
            }
            8 | 9 => {
                // SQLite's index names are the whole database's
                let s = format!("DROP INDEX {}_i{}", t.name, self.rng.below(3));
                (format!("{s} ON {}", t.name), vec![s], 0)
            }
            10..=29 => one(self.insert(t)),
            30..=41 => self.update(t),
            42..=47 => {
                let s = columns(t, "");
                one(format!("DELETE FROM {} WHERE {}", t.name, self.cond(&s, 1)))
            }
            _ => {
                changes = false;
                let (o, l) = self.select();
                (o, vec![l], 0)
            }
        };
        // a table of other types would mislead all that comes after, and names of indexes are not the same in both
        let ddl = ours.starts_with("CREATE") || ours.starts_with("DROP");
        if lite.len() == 1 && !ddl && self.rng.one_in(12) {
            let ours = self.garble(ours);
            return Stmt { lite: vec![ours.clone()], ours, answer: 0, divides: self.divides, changes, garbled: true };
        }
        Stmt { ours, lite, answer, divides: self.divides, changes, garbled: false }
    }

    /// Drops, doubles, swaps or exchanges words, but keeps it one statement.
    fn garble(&mut self, s: String) -> String {
        const WORDS: [&str; 16] =
            ["AND", "OR", "NOT", "(", ")", ",", "NULL", "IS", "a", "b", "1", "=", "<", "-", "DESC", "AS"];
        let mut w: Vec<&str> = s.split(' ').collect();
        for _ in 0..1 + self.rng.below(2) {
            let (i, j) = (self.rng.below(w.len() as u64) as usize, self.rng.below(w.len() as u64) as usize);
            match self.rng.below(4) {
                0 if w.len() > 1 => _ = w.remove(i),
                1 => w.insert(j, w[i]),
                2 => w.swap(i, j),
                _ => w[i] = self.rng.pick(&WORDS),
            }
        }
        let g = w.join(" ");
        let whole = first(format!("{g};").as_bytes()).is_some_and(|(a, _)| a.len() == g.len() + 1);
        // where a difference is known, let it not change a table
        if whole && (s.starts_with("SELECT") || !chained(&g)) { g } else { s }
    }

    /// The statement as somebody might type it.
    pub fn dress(&mut self, s: &str) -> String {
        let before = *self.rng.pick(&["", "", " ", "\n\t", "-- it's; a \"comment\n"]);
        let after = *self.rng.pick(&["", "", " ", " -- so;\n"]);
        format!("{before}{s}{after};")
    }
}
