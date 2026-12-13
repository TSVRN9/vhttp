//! `v0_path`: the path of a Rust v0 mangled symbol (docs/design/ct-asm.md §8, CTASM-R10, R13), a small spec of the
//! v0 grammar's productions (rust-lang RFC 2603, "Symbol Mangling v0", `<path>`, `<identifier>`, `<decimal-number>`,
//! `<base-62-number>`). Trusted spec (premise v), like the rest of `ctasm::elf`:
//!   symbol-name  = "_R" [decimal-number] path [instantiating-crate]
//!   path         = "C" identifier | "N" namespace path identifier | "I" path {generic-arg} "E"
//!   identifier   = [disambiguator] ["u"] decimal-number ["_"] bytes ;  disambiguator = "s" base-62-number
//! Crate disambiguators are dropped. The reading is a prefix reading: the generic arguments of an `I` and anything
//! after the path (an instantiating crate, a `.llvm.N` suffix) are not examined, since only the path is used.
//! Namespaces outside `a`-`z` (closures `C`, shims `S`), punycode identifiers (`u`) and every other production
//! (`M`, `X`, `Y`, `B` backrefs) give `None`.
use vstd::prelude::*;

verus! {

pub open spec fn is_digit(c: u8) -> bool { 48 <= c <= 57 }

pub open spec fn is_b62(c: u8) -> bool { is_digit(c) || (65 <= c <= 90) || (97 <= c <= 122) }

/// The end and value of the maximal digit run at `p`, starting from value `acc`.
pub open spec fn dec_run(s: Seq<u8>, p: int, acc: nat) -> (int, nat)
    decreases s.len() - p,
{
    if 0 <= p < s.len() && is_digit(s[p]) { dec_run(s, p + 1, acc * 10 + (s[p] - 48) as nat) } else { (p, acc) }
}

/// `<decimal-number> = "0" | [1-9][0-9]*` at `p`: its end and value.
pub open spec fn dec(s: Seq<u8>, p: int) -> Option<(int, nat)> {
    if 0 <= p < s.len() && s[p] == 48 { Some((p + 1, 0nat)) }
    else if 0 <= p < s.len() && 49 <= s[p] <= 57 { Some(dec_run(s, p, 0)) }
    else { None }
}

/// The end of `{[0-9a-zA-Z]} "_"` at `p`.
pub open spec fn b62_end(s: Seq<u8>, p: int) -> Option<int>
    decreases s.len() - p,
{
    if 0 <= p < s.len() && is_b62(s[p]) { b62_end(s, p + 1) }
    else if 0 <= p < s.len() && s[p] == 95 { Some(p + 1) }
    else { None }
}

/// An identifier at `p`, disambiguator dropped: its end and its bytes.
pub open spec fn ident(s: Seq<u8>, p: int) -> Option<(int, Seq<u8>)> {
    let p1 = if 0 <= p < s.len() && s[p] == 115 { b62_end(s, p + 1) } else { Some(p) };
    match p1 {
        None => None,
        Some(p1) => if 0 <= p1 < s.len() && s[p1] == 117 { None } else {
            match dec(s, p1) {
                None => None,
                Some((q, n)) => {
                    let q2 = if q < s.len() && s[q] == 95 { q + 1 } else { q };
                    if q2 + n <= s.len() { Some((q2 + n, s.subrange(q2, q2 + n as int))) } else { None }
                },
            }
        },
    }
}

/// A `C`/`N` path chain at `p`: its end and its segments `[crate, module.., item]`.
pub open spec fn chain(s: Seq<u8>, p: int) -> Option<(int, Seq<Seq<u8>>)>
    decreases s.len() - p,
{
    if 0 <= p < s.len() && s[p] == 67 {
        match ident(s, p + 1) { Some((q, n)) => Some((q, seq![n])), None => None }
    } else if 0 <= p && p + 1 < s.len() && s[p] == 78 && 97 <= s[p + 1] <= 122 {
        match chain(s, p + 2) {
            Some((q, segs)) => match ident(s, q) { Some((r, n)) => Some((r, segs.push(n))), None => None },
            None => None,
        }
    } else { None }
}

/// The path segments of a v0 symbol: `Some([crate, module.., item])` for an `N`/`C` path, an `I` path's inner path
/// for a generic instance; `None` for anything else (legacy `_ZN` included).
pub open spec fn v0_path(sym: Seq<u8>) -> Option<Seq<Seq<u8>>> {
    if sym.len() >= 3 && sym[0] == 95 && sym[1] == 82 {
        let p = dec_run(sym, 2, 0).0;
        if 0 <= p < sym.len() && sym[p] == 73 {
            match chain(sym, p + 1) { Some((_, segs)) => Some(segs), None => None }
        } else {
            match chain(sym, p) { Some((_, segs)) => Some(segs), None => None }
        }
    } else { None }
}

/// Spec sanity witness: a crate-root-qualified function, a generic instance and a legacy name.
proof fn witness_v0_path()
    ensures
        v0_path(seq![95u8, 82u8, 78u8, 118u8, 78u8, 116u8, 67u8, 115u8, 51u8, 50u8, 99u8, 53u8, 78u8, 76u8, 54u8, 122u8, 101u8, 49u8, 80u8, 95u8, 54u8, 99u8, 114u8, 121u8, 112u8, 116u8, 111u8, 52u8, 112u8, 50u8, 53u8, 54u8, 49u8, 52u8, 115u8, 99u8, 97u8, 108u8, 97u8, 114u8, 95u8, 109u8, 117u8, 108u8, 116u8, 95u8, 99u8, 116u8]) == Some(seq![seq![99u8, 114u8, 121u8, 112u8, 116u8, 111u8], seq![112u8, 50u8, 53u8, 54u8], seq![115u8, 99u8, 97u8, 108u8, 97u8, 114u8, 95u8, 109u8, 117u8, 108u8, 116u8, 95u8, 99u8, 116u8]]),
        v0_path(seq![95u8, 82u8, 73u8, 78u8, 118u8, 78u8, 116u8, 67u8, 115u8, 51u8, 50u8, 99u8, 53u8, 78u8, 76u8, 54u8, 122u8, 101u8, 49u8, 80u8, 95u8, 52u8, 99u8, 111u8, 114u8, 101u8, 57u8, 112u8, 97u8, 110u8, 105u8, 99u8, 107u8, 105u8, 110u8, 103u8, 53u8, 112u8, 97u8, 110u8, 105u8, 99u8, 73u8, 78u8, 116u8, 66u8, 50u8, 95u8, 51u8, 70u8, 111u8, 111u8, 69u8]) == Some(seq![seq![99u8, 111u8, 114u8, 101u8], seq![112u8, 97u8, 110u8, 105u8, 99u8, 107u8, 105u8, 110u8, 103u8], seq![112u8, 97u8, 110u8, 105u8, 99u8]]),
        v0_path(seq![95u8, 90u8, 78u8, 52u8, 99u8, 111u8, 114u8, 101u8, 57u8, 112u8, 97u8, 110u8, 105u8, 99u8, 107u8, 105u8, 110u8, 103u8, 53u8, 112u8, 97u8, 110u8, 105u8, 99u8, 49u8, 55u8, 104u8, 48u8, 49u8, 50u8, 51u8, 52u8, 53u8, 54u8, 55u8, 56u8, 57u8, 97u8, 98u8, 99u8, 100u8, 101u8, 102u8, 69u8]) is None,
{
    assert(v0_path(seq![95u8, 82u8, 78u8, 118u8, 78u8, 116u8, 67u8, 115u8, 51u8, 50u8, 99u8, 53u8, 78u8, 76u8, 54u8, 122u8, 101u8, 49u8, 80u8, 95u8, 54u8, 99u8, 114u8, 121u8, 112u8, 116u8, 111u8, 52u8, 112u8, 50u8, 53u8, 54u8, 49u8, 52u8, 115u8, 99u8, 97u8, 108u8, 97u8, 114u8, 95u8, 109u8, 117u8, 108u8, 116u8, 95u8, 99u8, 116u8]) == Some(seq![seq![99u8, 114u8, 121u8, 112u8, 116u8, 111u8], seq![112u8, 50u8, 53u8, 54u8], seq![115u8, 99u8, 97u8, 108u8, 97u8, 114u8, 95u8, 109u8, 117u8, 108u8, 116u8, 95u8, 99u8, 116u8]])) by (compute);
    assert(v0_path(seq![95u8, 82u8, 73u8, 78u8, 118u8, 78u8, 116u8, 67u8, 115u8, 51u8, 50u8, 99u8, 53u8, 78u8, 76u8, 54u8, 122u8, 101u8, 49u8, 80u8, 95u8, 52u8, 99u8, 111u8, 114u8, 101u8, 57u8, 112u8, 97u8, 110u8, 105u8, 99u8, 107u8, 105u8, 110u8, 103u8, 53u8, 112u8, 97u8, 110u8, 105u8, 99u8, 73u8, 78u8, 116u8, 66u8, 50u8, 95u8, 51u8, 70u8, 111u8, 111u8, 69u8]) == Some(seq![seq![99u8, 111u8, 114u8, 101u8], seq![112u8, 97u8, 110u8, 105u8, 99u8, 107u8, 105u8, 110u8, 103u8], seq![112u8, 97u8, 110u8, 105u8, 99u8]])) by (compute);
    assert(v0_path(seq![95u8, 90u8, 78u8, 52u8, 99u8, 111u8, 114u8, 101u8, 57u8, 112u8, 97u8, 110u8, 105u8, 99u8, 107u8, 105u8, 110u8, 103u8, 53u8, 112u8, 97u8, 110u8, 105u8, 99u8, 49u8, 55u8, 104u8, 48u8, 49u8, 50u8, 51u8, 52u8, 53u8, 54u8, 55u8, 56u8, 57u8, 97u8, 98u8, 99u8, 100u8, 101u8, 102u8, 69u8]) is None) by (compute);
}

} // verus!
