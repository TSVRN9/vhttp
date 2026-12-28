//! 9b5 P10, the exec half (F-H3 H3-2): request and trailer validation folded over a field section's lines as they
//! complete, O(1) per line, from the per-line summaries the QPACK section machine computes (`qpack::section::LineSum`).
//! `ValX` abstracts `req_machine::val_run` over the lines folded so far (`valx_abs`): its flags and saturated counters
//! are the fold's, and each kept value is held as its line's index (`find_name`), never copied. At the section's end
//! `decide` reads `rfc_validate_request` off it (`req_machine::theorem_validate`), and `tr` is `rfc_validate_trailers`.
use crate::message::*;
use crate::qpack::section::*;
use byteq::chunks::MAX_LINES;
// Spec-only uses, erased by a plain `cargo build`.
#[allow(unused_imports)]
use crate::req_machine::*;
use vstd::prelude::*;

verus! {

type Fields = Seq<(Seq<u8>, Seq<u8>)>;

// =============================================================================
// Name classes and the literals they stand for
// =============================================================================

/// A name's class is its literal's, and the literals are distinct, so a class test is the name test.
pub proof fn lemma_class(n: Seq<u8>)
    ensures
        (name_class(n) == NC_METHOD) == (n == lit_method()),
        (name_class(n) == NC_SCHEME) == (n == lit_scheme()),
        (name_class(n) == NC_AUTHORITY) == (n == lit_authority()),
        (name_class(n) == NC_PATH) == (n == lit_path()),
        (name_class(n) == NC_CONNECTION) == (n == lit_connection()),
        (name_class(n) == NC_KEEP_ALIVE) == (n == lit_keep_alive()),
        (name_class(n) == NC_PROXY_CONNECTION) == (n == lit_proxy_connection()),
        (name_class(n) == NC_TRANSFER_ENCODING) == (n == lit_transfer_encoding()),
        (name_class(n) == NC_UPGRADE) == (n == lit_upgrade()),
        (name_class(n) == NC_TE) == (n == lit_te()),
        (name_class(n) == NC_CONTENT_LENGTH) == (n == lit_content_length()),
        (name_class(n) == NC_COOKIE) == (n == lit_cookie()),
        (name_class(n) == NC_HOST) == (n == lit_host()),
        request_pseudo(n) == (NC_METHOD <= name_class(n) <= NC_PATH),
        conn_specific(n) == (NC_CONNECTION <= name_class(n) <= NC_UPGRADE),
{
    // Equal lengths are told apart by a byte.
    assert(lit_method()[1] != lit_scheme()[1]);
    assert(lit_method()[1] != lit_upgrade()[1]);
    assert(lit_scheme()[1] != lit_upgrade()[1]);
    assert(lit_authority()[1] != lit_connection()[1]);
    assert(lit_authority()[1] != lit_keep_alive()[1]);
    assert(lit_connection()[1] != lit_keep_alive()[1]);
}

// =============================================================================
// The fold's state and its abstraction
// =============================================================================

/// The validation fold after some lines: `req_machine::ValS`'s flags and counters, and the first line of each kept
/// name (the value is read from the section when needed).
#[derive(Clone, Copy)]
pub struct ValX {
    pub syn: bool,
    pub reg: bool,
    pub pf: bool,
    pub nconn: bool,
    pub clok: bool,
    pub tr: bool,
    pub c_method: u8,
    pub c_scheme: u8,
    pub c_authority: u8,
    pub c_path: u8,
    pub c_host: u8,
    pub method: Option<usize>,
    pub scheme: Option<usize>,
    pub authority: Option<usize>,
    pub path: Option<usize>,
    pub host: Option<usize>,
    /// Lines folded.
    pub n: usize,
}

pub open spec fn ix(o: Option<usize>) -> Option<int> {
    match o {
        Some(i) => Some(i as int),
        None => None,
    }
}

/// `x` is the fold over the lines `f`.
pub open spec fn valx_abs(x: ValX, f: Fields) -> bool {
    let s = val_run(val_init(), f);
    &&& x.n == f.len()
    &&& x.syn == s.syn
    &&& x.reg == s.reg
    &&& x.pf == s.pf
    &&& x.nconn == s.nconn
    &&& x.clok == s.clok
    &&& x.tr == s.tr
    &&& x.c_method as nat == s.c_method
    &&& x.c_scheme as nat == s.c_scheme
    &&& x.c_authority as nat == s.c_authority
    &&& x.c_path as nat == s.c_path
    &&& x.c_host as nat == s.c_host
    &&& ix(x.method) == find_name(f, lit_method())
    &&& ix(x.scheme) == find_name(f, lit_scheme())
    &&& ix(x.authority) == find_name(f, lit_authority())
    &&& ix(x.path) == find_name(f, lit_path())
    &&& ix(x.host) == find_name(f, lit_host())
}

/// `find_name`'s result is the first line with the name.
pub proof fn lemma_find(s: Fields, name: Seq<u8>)
    ensures
        match find_name(s, name) {
            Some(k) => 0 <= k < s.len() && s[k].0 == name && forall|j: int| 0 <= j < k ==> (#[trigger] s[j]).0
                != name,
            None => forall|j: int| 0 <= j < s.len() ==> (#[trigger] s[j]).0 != name,
        },
    decreases s.len(),
{
    if s.len() > 0 {
        lemma_find(s.drop_last(), name);
        assert forall|j: int| 0 <= j < s.len() - 1 implies s.drop_last()[j] == #[trigger] s[j] by {}
    }
}

/// A first line before `m` is the first line of the lines before `m`.
pub proof fn lemma_find_take(s: Fields, name: Seq<u8>, k: int, m: int)
    requires
        find_name(s, name) == Some(k),
        k < m <= s.len(),
    ensures
        find_name(s.take(m), name) == Some(k),
    decreases s.len(),
{
    if m == s.len() {
        assert(s.take(m) =~= s);
    } else {
        let p = s.drop_last();
        lemma_find(p, name);
        lemma_find(s, name);
        if find_name(p, name) is None {
            assert(p[k] == s[k]);
        }
        assert(find_name(p, name) == Some(k));
        assert(s.take(m) =~= p.take(m));
        lemma_find_take(p, name, k, m);
    }
}

/// `find_name` after a push.
proof fn lemma_find_push(s: Fields, x: (Seq<u8>, Seq<u8>), name: Seq<u8>)
    ensures
        find_name(s.push(x), name) == match find_name(s, name) {
            Some(k) => Some(k),
            None => if x.0 == name {
                Some(s.len() as int)
            } else {
                None
            },
        },
{
    assert(s.push(x).drop_last() =~= s);
}

/// A counter saturated at 2 (`count2`).
pub fn cnt(c: u8, hit: bool) -> (r: u8)
    requires
        c <= 2,
    ensures
        r as nat == count2(c as nat, hit),
{
    if hit && c < 2 {
        c + 1
    } else {
        c
    }
}

/// The first line of a name (`find_name` after a push).
pub fn first(o: Option<usize>, hit: bool, i: usize) -> (r: Option<usize>)
    ensures
        r == (if o is None && hit {
            Some(i)
        } else {
            o
        }),
{
    if o.is_none() && hit {
        Some(i)
    } else {
        o
    }
}

/// `step`'s result, field by field.
pub open spec fn valx_next(x: ValX, sm: LineSum) -> ValX {
    let c = sm.class;
    let rp = c == NC_METHOD || c == NC_SCHEME || c == NC_AUTHORITY || c == NC_PATH;
    let cs = NC_CONNECTION <= c && c <= NC_UPGRADE;
    let fst = |o: Option<usize>, hit: bool| if o is None && hit {
        Some(x.n)
    } else {
        o
    };
    ValX {
        syn: x.syn && (rp || sm.name_ok) && sm.value_ok,
        reg: x.reg || !sm.pseudo,
        pf: x.pf && !(x.reg && sm.pseudo),
        nconn: x.nconn && !cs && (c != NC_TE || sm.trailers),
        clok: x.clok && (c != NC_CONTENT_LENGTH || (sm.cl && sm.eq_prev)),
        tr: x.tr && !sm.pseudo && sm.name_ok && sm.value_ok && !cs && c != NC_TE,
        c_method: count2(x.c_method as nat, c == NC_METHOD) as u8,
        c_scheme: count2(x.c_scheme as nat, c == NC_SCHEME) as u8,
        c_authority: count2(x.c_authority as nat, c == NC_AUTHORITY) as u8,
        c_path: count2(x.c_path as nat, c == NC_PATH) as u8,
        c_host: count2(x.c_host as nat, c == NC_HOST) as u8,
        method: fst(x.method, c == NC_METHOD),
        scheme: fst(x.scheme, c == NC_SCHEME),
        authority: fst(x.authority, c == NC_AUTHORITY),
        path: fst(x.path, c == NC_PATH),
        host: fst(x.host, c == NC_HOST),
        n: (x.n + 1) as usize,
    }
}

/// The counters stay saturated at 2.
proof fn lemma_counts(f: Fields)
    ensures
        ({
            let s = val_run(val_init(), f);
            s.c_method <= 2 && s.c_scheme <= 2 && s.c_authority <= 2 && s.c_path <= 2 && s.c_host <= 2
        }),
    decreases f.len(),
{
    if f.len() > 0 {
        lemma_counts(f.drop_last());
    }
}

/// One line: the flags.
proof fn lemma_step_flags(x: ValX, sm: LineSum, ff: Fields)
    requires
        valx_abs(x, ff.take(x.n as int)),
        x.n < ff.len(),
        line_sum_ok(ff, x.n as int, sm),
    ensures
        ({
            let s1 = val_run(val_init(), ff.take(x.n + 1));
            let y = valx_next(x, sm);
            &&& y.syn == s1.syn
            &&& y.reg == s1.reg
            &&& y.pf == s1.pf
            &&& y.nconn == s1.nconn
            &&& y.clok == s1.clok
            &&& y.tr == s1.tr
        }),
{
    let i = x.n as int;
    let f = ff.take(i);
    let l = ff[i];
    assert(f.push(l) =~= ff.take(i + 1));
    assert(f.push(l).drop_last() =~= f);
    lemma_class(l.0);
    lemma_val_inv(f);
}

/// One line: the counters and the kept lines.
proof fn lemma_step_keep(x: ValX, sm: LineSum, ff: Fields)
    requires
        valx_abs(x, ff.take(x.n as int)),
        x.n < ff.len(),
        line_sum_ok(ff, x.n as int, sm),
    ensures
        ({
            let f1 = ff.take(x.n + 1);
            let s1 = val_run(val_init(), f1);
            let y = valx_next(x, sm);
            &&& y.c_method as nat == s1.c_method
            &&& y.c_scheme as nat == s1.c_scheme
            &&& y.c_authority as nat == s1.c_authority
            &&& y.c_path as nat == s1.c_path
            &&& y.c_host as nat == s1.c_host
            &&& ix(y.method) == find_name(f1, lit_method())
            &&& ix(y.scheme) == find_name(f1, lit_scheme())
            &&& ix(y.authority) == find_name(f1, lit_authority())
            &&& ix(y.path) == find_name(f1, lit_path())
            &&& ix(y.host) == find_name(f1, lit_host())
        }),
{
    let i = x.n as int;
    let f = ff.take(i);
    let l = ff[i];
    assert(f.push(l) =~= ff.take(i + 1));
    assert(f.push(l).drop_last() =~= f);
    lemma_class(l.0);
    lemma_counts(f);
    lemma_find_push(f, l, lit_method());
    lemma_find_push(f, l, lit_scheme());
    lemma_find_push(f, l, lit_authority());
    lemma_find_push(f, l, lit_path());
    lemma_find_push(f, l, lit_host());
}

proof fn lemma_step(x: ValX, sm: LineSum, ff: Fields)
    requires
        valx_abs(x, ff.take(x.n as int)),
        x.n < ff.len() <= MAX_LINES,
        line_sum_ok(ff, x.n as int, sm),
    ensures
        valx_abs(valx_next(x, sm), ff.take(x.n + 1)),
        x.c_method <= 2 && x.c_scheme <= 2 && x.c_authority <= 2 && x.c_path <= 2 && x.c_host <= 2,
{
    lemma_step_flags(x, sm, ff);
    lemma_step_keep(x, sm, ff);
    lemma_counts(ff.take(x.n as int));
}

/// The fold's trailer flag is `rfc_validate_trailers` (P10's trailer theorem).
pub proof fn lemma_trailers(x: ValX, f: Fields)
    requires
        valx_abs(x, f),
    ensures
        x.tr == rfc_validate_trailers(f),
{
    theorem_trailers(f);
}

/// `pf` says the pseudo-headers come first.
proof fn lemma_pf(x: ValX, f: Fields)
    requires
        valx_abs(x, f),
        x.pf,
    ensures
        pseudo_first(f),
{
    lemma_val_inv(f);
}

/// `pseudo_first`: the `:authority` line `a` comes before the `host` line `h`, so `eq_prev` compares the two.
#[verifier::spinoff_prover]
proof fn lemma_host_prev(f: Fields, a: int, h: int, sh: LineSum)
    requires
        pseudo_first(f),
        0 <= a < f.len(),
        0 <= h < f.len(),
        f[a].0 == lit_authority(),
        f[h].0 == lit_host(),
        find_name(f, lit_authority()) == Some(a),
        line_sum_ok(f, h, sh),
    ensures
        sh.eq_prev == (f[h].1 == f[a].1),
{
    // `pseudo_first`: the `:authority` line comes before the `host` line.
    assert(is_pseudo(lit_authority()));
    assert(!is_pseudo(lit_host()));
    if h < a {
        assert(!is_pseudo(f[h].0) ==> !is_pseudo(f[a].0));
    }
    assert(lit_host().len() != lit_authority().len());
    lemma_find_take(f, lit_authority(), a, h);
    lemma_class(f[h].0);
}

/// `rfc_path_ok` for the `:method` line `m` and the `:path` line `p`, off the section. O(1).
fn path_ok(sec: &Section, m: usize, p: usize) -> (r: bool)
    requires
        sec.wf(),
        m < sec@.len(),
        p < sec@.len(),
    ensures
        r == rfc_path_ok(sec@[m as int].1, sec@[p as int].1),
{
    let n = sec.value_len(p);
    if n == 0 {
        return false;
    }
    let b = sec.value_byte(p, 0);
    if b == 47 {
        let s = sec.sum(p);
        proof {
            sec.lemma_wf();
            assert(line_sum_ok(sec@, p as int, s));
        }
        return s.pch;
    }
    if !(n == 1 && b == 42 && sec.value_len(m) == 7) {
        return false;
    }
    let ghost v = sec@[m as int].1;
    let r = sec.value_byte(m, 0) == 79 && sec.value_byte(m, 1) == 80 && sec.value_byte(m, 2) == 84 && sec.value_byte(m, 3)
        == 73 && sec.value_byte(m, 4) == 79 && sec.value_byte(m, 5) == 78 && sec.value_byte(m, 6) == 83;
    proof {
        if r {
            assert(v =~= lit_options());
        }
    }
    r
}

impl ValX {
    pub fn new() -> (r: ValX)
        ensures
            valx_abs(r, Seq::empty()),
    {
        ValX {
            syn: true,
            reg: false,
            pf: true,
            nconn: true,
            clok: true,
            tr: true,
            c_method: 0,
            c_scheme: 0,
            c_authority: 0,
            c_path: 0,
            c_host: 0,
            method: None,
            scheme: None,
            authority: None,
            path: None,
            host: None,
            n: 0,
        }
    }

    /// Folds line `n` of `ff` from its summary `sm`: O(1).
    pub fn step(&mut self, sm: LineSum, Ghost(ff): Ghost<Fields>)
        requires
            valx_abs(*old(self), ff.take(old(self).n as int)),
            old(self).n < ff.len() <= MAX_LINES,
            line_sum_ok(ff, old(self).n as int, sm),
        ensures
            valx_abs(*final(self), ff.take(old(self).n + 1)),
    {
        proof {
            lemma_step(*self, sm, ff);
        }
        let c = sm.class;
        let rp = c == NC_METHOD || c == NC_SCHEME || c == NC_AUTHORITY || c == NC_PATH;
        let cs = NC_CONNECTION <= c && c <= NC_UPGRADE;
        let i = self.n;
        *self = ValX {
            syn: self.syn && (rp || sm.name_ok) && sm.value_ok,
            reg: self.reg || !sm.pseudo,
            pf: self.pf && !(self.reg && sm.pseudo),
            nconn: self.nconn && !cs && (c != NC_TE || sm.trailers),
            clok: self.clok && (c != NC_CONTENT_LENGTH || (sm.cl && sm.eq_prev)),
            tr: self.tr && !sm.pseudo && sm.name_ok && sm.value_ok && !cs && c != NC_TE,
            c_method: cnt(self.c_method, c == NC_METHOD),
            c_scheme: cnt(self.c_scheme, c == NC_SCHEME),
            c_authority: cnt(self.c_authority, c == NC_AUTHORITY),
            c_path: cnt(self.c_path, c == NC_PATH),
            c_host: cnt(self.c_host, c == NC_HOST),
            method: first(self.method, c == NC_METHOD, i),
            scheme: first(self.scheme, c == NC_SCHEME, i),
            authority: first(self.authority, c == NC_AUTHORITY, i),
            path: first(self.path, c == NC_PATH, i),
            host: first(self.host, c == NC_HOST, i),
            n: i + 1,
        };
    }

    /// `rfc_validate_request` of the whole section, from the fold over all its lines: `None` for its error,
    /// `Some(true)` for a CONNECT, `Some(false)` for a request. O(1).
    pub fn decide(&self, sec: &Section) -> (r: Option<bool>)
        requires
            sec.wf(),
            valx_abs(*self, sec@),
        ensures
            match rfc_validate_request(sec@) {
                Err(_) => r is None,
                Ok(SpecRequestHead::Connect { .. }) => r == Some(true),
                Ok(SpecRequestHead::Request(_)) => r == Some(false),
            },
    {
        let ghost f = sec@;
        proof {
            sec.lemma_wf();
            theorem_validate(f);
            lemma_val_inv(f);
            lemma_find(f, lit_method());
            lemma_find(f, lit_scheme());
            lemma_find(f, lit_authority());
            lemma_find(f, lit_path());
            lemma_find(f, lit_host());
        }
        if !(self.syn && self.pf && self.c_method <= 1 && self.c_scheme <= 1 && self.c_authority <= 1 && self.c_path
            <= 1 && self.c_host <= 1 && self.nconn && self.clok) {
            return None;
        }
        let m = match self.method {
            None => return None,
            Some(m) => m,
        };
        let ms = sec.sum(m);
        proof {
            assert(line_sum_ok(f, m as int, ms));
        }
        if ms.connect {
            if self.scheme.is_none() && self.path.is_none() {
                if let Some(a) = self.authority {
                    let s_a = sec.sum(a);
                    proof {
                        assert(line_sum_ok(f, a as int, s_a));
                    }
                    if s_a.af {
                        return Some(true);
                    }
                }
            }
            return None;
        }
        let (s, p) = match (self.scheme, self.path) {
            (Some(s), Some(p)) => (s, p),
            _ => return None,
        };
        let ss = sec.sum(s);
        proof {
            assert(line_sum_ok(f, s as int, ss));
        }
        if !ms.tok || !ss.sch || !path_ok(sec, m, p) {
            return None;
        }
        if self.auth_ok(sec, s) {
            Some(false)
        } else {
            None
        }
    }

    /// `authority_ok` for the request's `:scheme` line `s`, its first `:authority` and `host`, when the lines are
    /// in order (`pseudo_first`). O(1).
    fn auth_ok(&self, sec: &Section, s: usize) -> (r: bool)
        requires
            sec.wf(),
            valx_abs(*self, sec@),
            self.pf,
            ix(self.scheme) == Some(s as int),
        ensures
            r == authority_ok(sec@[s as int].1, lookup(sec@, lit_authority()), lookup(sec@, lit_host())),
    {
        let ghost f = sec@;
        proof {
            sec.lemma_wf();
            lemma_pf(*self, f);
            lemma_find(f, lit_scheme());
            lemma_find(f, lit_authority());
            lemma_find(f, lit_host());
        }
        let ss = sec.sum(s);
        proof {
            assert(line_sum_ok(f, s as int, ss));
        }
        if !(ss.http || ss.https) {
            return match self.authority {
                Some(a) => {
                    let sa = sec.sum(a);
                    proof {
                        assert(line_sum_ok(f, a as int, sa));
                    }
                    sa.auth
                },
                None => true,
            };
        }
        match (self.authority, self.host) {
            (None, None) => false,
            (Some(a), None) => {
                let sa = sec.sum(a);
                proof {
                    assert(line_sum_ok(f, a as int, sa));
                }
                sec.value_len(a) > 0 && sec.value_byte(a, 0) != 58 && sa.no_at && sa.auth
            },
            (None, Some(h)) => {
                let sh = sec.sum(h);
                proof {
                    assert(line_sum_ok(f, h as int, sh));
                }
                sec.value_len(h) > 0 && sec.value_byte(h, 0) != 58 && sh.no_at && sh.auth
            },
            (Some(a), Some(h)) => {
                let sa = sec.sum(a);
                let sh = sec.sum(h);
                proof {
                    assert(line_sum_ok(f, a as int, sa));
                    assert(line_sum_ok(f, h as int, sh));
                    lemma_host_prev(f, a as int, h as int, sh);
                }
                sec.value_len(a) > 0 && sec.value_byte(a, 0) != 58 && sh.eq_prev && sa.no_at && sa.auth
            },
        }
    }
}

} // verus!
