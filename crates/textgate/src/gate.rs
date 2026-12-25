//! The verdict. `args` and `files` are `inputs` (crates/os/examples/textgate.rs)'s: `args[0]` the mode (`check` or `pins`), `args[1]` git's index file,
//! `args[2..]` the tracked files as `git ls-files` lists them, run at the repository's root; `files[i]` is what `args[i]` holds.
use crate::adapter::*;
use crate::asks::*;
use crate::bytes::*;
use crate::code::*;
use crate::index::*;
use crate::lex::*;
use crate::marks::*;
use crate::pins::*;
use vstd::prelude::*;

verus! {

pub open spec fn is_code(name: Seq<u8>) -> bool { begins(name, b"crates/"@) && ends_in(name, b".rs"@) }

/// The first `/` at or after `i`, or the end.
pub open spec fn slash(n: Seq<u8>, i: int) -> int
    decreases n.len() - i,
{
    if 0 <= i < n.len() && n[i] != 47 { slash(n, i + 1) } else { i }
}

/// `crates/NAME/src/..`.
pub open spec fn in_src(name: Seq<u8>) -> bool { sub_at(name, slash(name, 7), b"/src/"@) }

/// No conflict marker; in TRUSTED.md no row for a trusted crypto fn (there is none left); in a crate's Rust file, tokens
/// and no escape hatch; in src/, no `mod` inside a macro call other than `verus!`; in the src/ of a crate that holds
/// secrets, no `Debug` derived outside `test-support`.
pub open spec fn file_ok(name: Seq<u8>, s: Seq<u8>) -> bool {
    &&& !file_marks(s)
    &&& name == b"TRUSTED.md"@ ==> !line_opens(s, b"| crypto::"@)
    &&& is_code(name) ==> toks(s) is Some && !escapes(s, toks(s)->0)
    &&& is_code(name) && in_src(name) ==> !hides_mod(s, toks(s)->0)
    &&& is_code(name) && in_src(name) && secret_crate(name) ==> !derives_debug(s, toks(s)->0)
}

/// The pin lines of files `2..k`.
pub open spec fn all_pins(names: Seq<Seq<u8>>, files: Seq<Seq<u8>>, k: int) -> Seq<u8>
    decreases k,
{
    if k <= 2 { seq![] } else {
        all_pins(names, files, k - 1) + if is_code(names[k - 1]) && in_src(names[k - 1]) { render(names[k - 1], files[k - 1]) } else { seq![] }
    }
}

/// How many places in a file ask the allocator otherwise than through byteq.
pub open spec fn file_asks(name: Seq<u8>, s: Seq<u8>) -> nat {
    if is_code(name) && in_src(name) && asking(name) { asks(s) } else { 0 }
}

/// How many in files `2..k`.
pub open spec fn all_asks(names: Seq<Seq<u8>>, files: Seq<Seq<u8>>, k: int) -> nat
    decreases k,
{
    if k <= 2 { 0 } else { all_asks(names, files, k - 1) + file_asks(names[k - 1], files[k - 1]) }
}

/// File `i` is tools/textgate-pins.txt and holds exactly the pin lines.
pub open spec fn pinned(names: Seq<Seq<u8>>, files: Seq<Seq<u8>>, i: int) -> bool {
    names[i] == b"tools/textgate-pins.txt"@ && files[i] == all_pins(names, files, names.len() as int)
}

/// The claim of a passing run: the names are the index's whole list and every file was read, every file is `file_ok`, and
/// the tracked pin file is current, the adapter crates/os leaves no contract unchecked, and at most `MAX_ASKS` places of the
/// shipped crates ask the allocator otherwise than through byteq.
pub open spec fn gate_ok(names: Seq<Seq<u8>>, files: Seq<Seq<u8>>) -> bool {
    &&& index_lists(names, files)
    &&& forall|i: int| 2 <= i < names.len() ==> #[trigger] file_ok(names[i], files[i])
    &&& exists|i: int| 2 <= i < names.len() && #[trigger] pinned(names, files, i)
    &&& adapter_ok(names, files)
    &&& all_asks(names, files, names.len() as int) <= MAX_ASKS
}

pub enum Verdict {
    /// `gate_ok`, with a line to print.
    Ok(Vec<u8>),
    /// Mode `pins`: what tools/textgate-pins.txt must hold.
    Pins(Vec<u8>),
    /// Why not.
    Fail(Vec<u8>),
}

fn x_in_src(n: &[u8]) -> (r: bool)
    ensures r == in_src(n@),
{
    if n.len() < 7 { return false; }
    let mut j: usize = 7;
    while j < n.len() && n[j] != 47
        invariant 7 <= j <= n@.len(), slash(n@, j as int) == slash(n@, 7),
        ensures 7 <= j <= n@.len(), slash(n@, 7) == j,
        decreases n.len() - j,
    {
        j += 1;
    }
    x_at(n, j, b"/src/")
}

/// `name:line: what` for the byte offset `o`.
fn note(msg: &mut Vec<u8>, name: &[u8], s: &[u8], o: usize, what: &[u8]) {
    let mut nl: usize = 0;
    let mut i: usize = 0;
    while i < o && i < s.len()
        invariant i <= s@.len(), nl <= i,
        decreases s.len() - i,
    {
        if s[i] == 10 { nl += 1; }
        i += 1;
    }
    push_all(msg, name);
    push_all(msg, b":");
    push_num(msg, if nl < usize::MAX { nl + 1 } else { nl });
    push_all(msg, what);
}

/// `file_ok` and `file_asks`, and appends the file's pin lines.
fn x_file(name: &[u8], s: &[u8], pins: &mut Vec<u8>, msg: &mut Vec<u8>) -> (r: (bool, usize))
    ensures
        r.0 == file_ok(name@, s@),
        r.1 == file_asks(name@, s@),
        final(pins)@ == old(pins)@ + if is_code(name@) && in_src(name@) { render(name@, s@) } else { seq![] },
{
    let mut ok = true;
    let mut n: usize = 0;
    if let Some(m) = x_file_marks(s) {
        note(msg, name, s, m, b": unresolved merge conflict marker\n");
        ok = false;
    }
    if x_eq(name, b"TRUSTED.md") && x_line_opens(s, b"| crypto::") {
        push_all(msg, b"TRUSTED.md: a `| crypto::` row, but no crypto fn is trusted\n");
        ok = false;
    }
    if !(x_starts(name, b"crates/") && x_ends(name, b".rs")) {
        proof { assert(pins@ =~= old(pins)@ + seq![]); }
        return (ok, 0);
    }
    let (ts, o) = x_lex(s);
    match ts {
        Some(ts) => {
            if let Some(i) = x_escapes(s, &ts) {
                note(msg, name, s, ts[i].lo, b": unaccounted escape hatch\n");
                ok = false;
            }
            let src = x_in_src(name);
            if src && x_secret_crate(name) {
                if let Some(i) = x_derives_debug(s, &ts) {
                    note(msg, name, s, ts[i].lo, b": `Debug` derived in a shipped build of a crate that holds secrets\n");
                    ok = false;
                }
            }
            if src {
                if let Some(i) = x_hides_mod(s, &ts) {
                    note(msg, name, s, ts[i].lo, b": `mod` inside a macro call, an attribute or an argument list\n");
                    ok = false;
                }
            }
            if src && x_asking(name) { n = x_asks(s, &ts); }
            if src { push_lines(pins, name, s, &ts); }
            else { proof { assert(pins@ =~= old(pins)@ + seq![]); } }
        },
        None => {
            note(msg, name, s, o, b": not lexed (a shebang, an unterminated literal or comment, a suffix on a quoted literal, or a non-ASCII byte in code)\n");
            ok = false;
            proof { assert(pins@ =~= old(pins)@ + seq![]); }
        },
    }
    (ok, n)
}

/// The first line where the pin file and the tree differ.
fn note_diff(msg: &mut Vec<u8>, have: &[u8], want: &[u8]) {
    let mut i: usize = 0;
    let mut b: usize = 0;
    while i < have.len() && i < want.len() && have[i] == want[i]
        invariant b <= i <= have@.len(), i <= want@.len(),
        decreases have.len() - i,
    {
        i += 1;
        if have[i - 1] == 10 { b = i; }
    }
    push_all(msg, b"tools/textgate-pins.txt is not what crates/*/src/ holds (scripts/textgate.sh --pins writes it; its diff is for review)\n  pinned: ");
    push_line_of(msg, have, b);
    push_all(msg, b"  tree:   ");
    push_line_of(msg, want, b);
}

fn push_line_of(msg: &mut Vec<u8>, s: &[u8], b: usize)
    requires b <= s@.len(),
{
    let mut e = b;
    while e < s.len() && s[e] != 10
        invariant b <= e <= s@.len(),
        decreases s.len() - e,
    {
        e += 1;
    }
    push_sub(msg, s, b, e);
    push_all(msg, b"\n");
}

/// The index of the current pin file.
fn x_pinned(args: &Vec<Vec<u8>>, files: &Vec<Vec<u8>>, pins: &Vec<u8>, msg: &mut Vec<u8>) -> (r: bool)
    requires args@.len() == files@.len(), pins@ == all_pins(all_bytes(args@), all_bytes(files@), args@.len() as int),
    ensures r == exists|i: int| 2 <= i < args@.len() && #[trigger] pinned(all_bytes(args@), all_bytes(files@), i),
{
    let ghost (ns, fs) = (all_bytes(args@), all_bytes(files@));
    let mut i: usize = 2;
    while i < args.len()
        invariant
            2 <= i, args@.len() == files@.len(), ns == all_bytes(args@), fs == all_bytes(files@), ns.len() == args@.len(),
            pins@ == all_pins(ns, fs, args@.len() as int),
            forall|j: int| 2 <= j < i && j < args@.len() ==> !#[trigger] pinned(ns, fs, j),
        decreases args.len() - i,
    {
        proof { assert(ns[i as int] == args@[i as int]@ && fs[i as int] == files@[i as int]@); }
        if x_eq(args[i].as_slice(), b"tools/textgate-pins.txt") {
            if x_eq(files[i].as_slice(), pins.as_slice()) {
                proof { assert(pinned(ns, fs, i as int)); }
                return true;
            }
            note_diff(msg, files[i].as_slice(), pins.as_slice());
        }
        i += 1;
    }
    false
}

/// `met`, and says what is not.
fn x_met(an: &[u8], a: &[u8], bn: &[u8], b: &[u8], msg: &mut Vec<u8>) -> (r: bool)
    ensures r == met(a@, b@),
{
    let ((ta, _), (tb, _)) = (x_lex(a), x_lex(b));
    let (Some(ta), Some(tb)) = (ta, tb) else { return false; };
    if let Some((i, k)) = x_unmet(a, &ta, b, &tb) {
        proof {
            let j = choose|j: int| #[trigger] unmet(a@, ta@, b@, tb@, j);
            assert(unmet(a@, toks(a@)->0, b@, toks(b@)->0, j));
            assert(!met(a@, b@));
        }
        note(msg, an, a, ta[i].lo, b": crates/os is not verified, and nothing would check the contract of `");
        push_text(msg, b, &tb, k, 0);
        push_all(msg, b" ");
        push_text(msg, b, &tb, k, 1);
        push_all(msg, b"` here\n");
        return false;
    }
    if let Some(k) = x_hidden(b, &tb) {
        proof {
            let j = choose|j: int| #[trigger] hidden(b@, tb@, j);
            assert(hidden(b@, toks(b@)->0, j));
            assert(!met(a@, b@));
        }
        note(msg, bn, b, tb[k].lo, b": a contract crates/os must meet may hide here (verus_spec, atomically or a macro definition)\n");
        return false;
    }
    true
}

/// `adapter_ok`: every pair of an adapter file and a file it can call into.
fn x_adapter(args: &Vec<Vec<u8>>, files: &Vec<Vec<u8>>, msg: &mut Vec<u8>) -> (r: bool)
    requires args@.len() == files@.len(),
    ensures r == adapter_ok(all_bytes(args@), all_bytes(files@)),
{
    let ghost (ns, fs) = (all_bytes(args@), all_bytes(files@));
    let mut ok = true;
    let mut i: usize = 2;
    while i < args.len()
        invariant
            2 <= i, args@.len() == files@.len(), ns == all_bytes(args@), fs == all_bytes(files@), ns.len() == args@.len(),
            ok ==> forall|a: int, b: int| 2 <= a < i && a < ns.len() && 2 <= b < ns.len() && in_adapter(ns[a]) && in_dep(ns[b])
                ==> #[trigger] met(fs[a], fs[b]),
            !ok ==> !adapter_ok(ns, fs),
        decreases args.len() - i,
    {
        proof { assert(ns[i as int] == args@[i as int]@ && fs[i as int] == files@[i as int]@); }
        if x_in_adapter(args[i].as_slice()) {
            let mut j: usize = 2;
            while j < args.len()
                invariant
                    2 <= i < args@.len(), 2 <= j, args@.len() == files@.len(), ns == all_bytes(args@), fs == all_bytes(files@),
                    ns.len() == args@.len(), in_adapter(ns[i as int]), fs[i as int] == files@[i as int]@,
                    ok ==> forall|a: int, b: int| 2 <= a < i && 2 <= b < ns.len() && in_adapter(ns[a]) && in_dep(ns[b])
                        ==> #[trigger] met(fs[a], fs[b]),
                    ok ==> forall|b: int| 2 <= b < j && b < ns.len() && in_dep(ns[b]) ==> #[trigger] met(fs[i as int], fs[b]),
                    !ok ==> !adapter_ok(ns, fs),
                decreases args.len() - j,
            {
                proof { assert(ns[j as int] == args@[j as int]@ && fs[j as int] == files@[j as int]@); }
                if x_in_dep(args[j].as_slice()) && !x_met(args[i].as_slice(), files[i].as_slice(), args[j].as_slice(), files[j].as_slice(), msg) {
                    proof { assert(!met(fs[i as int], fs[j as int])); }
                    ok = false;
                }
                j += 1;
            }
        }
        i += 1;
    }
    ok
}

/// `Ok` exactly in mode `check` on a tree that is `gate_ok`.
pub fn run(args: &Vec<Vec<u8>>, files: &Vec<Vec<u8>>) -> (r: Verdict)
    ensures
        r is Ok <==> args@.len() > 0 && args@[0]@ == b"check"@ && gate_ok(all_bytes(args@), all_bytes(files@)),
        r matches Verdict::Pins(p) ==> p@ == all_pins(all_bytes(args@), all_bytes(files@), args@.len() as int),
{
    let ghost (ns, fs) = (all_bytes(args@), all_bytes(files@));
    proof { assert(true) by { witness_lex_refuses(); } }
    let mut msg: Vec<u8> = Vec::new();
    let (l, at_k) = x_listed(args, files);
    if !l {
        push_all(&mut msg, b"git's index is unreadable, empty, not version 2 or unmerged, or a tracked file is missing, unreadable or not listed");
        if 2 <= at_k && at_k < args.len() {
            push_all(&mut msg, b", at ");
            push_all(&mut msg, args[at_k].as_slice());
        }
        push_all(&mut msg, b"\n");
        return Verdict::Fail(msg);
    }
    let mut pins: Vec<u8> = Vec::new();
    let mut ok = true;
    let mut n: usize = 0;
    let mut over = false;
    let mut k: usize = 2;
    proof { assert(pins@ =~= all_pins(ns, fs, 2)); }
    while k < args.len()
        invariant
            2 <= k <= args@.len(), args@.len() == files@.len(), ns == all_bytes(args@), fs == all_bytes(files@),
            pins@ == all_pins(ns, fs, k as int),
            ok == forall|i: int| 2 <= i < k ==> #[trigger] file_ok(ns[i], fs[i]),
            n <= MAX_ASKS, over == (all_asks(ns, fs, k as int) > MAX_ASKS), !over ==> n == all_asks(ns, fs, k as int),
        decreases args.len() - k,
    {
        proof { assert(ns[k as int] == args@[k as int]@ && fs[k as int] == files@[k as int]@); }
        let (f, a) = x_file(args[k].as_slice(), files[k].as_slice(), &mut pins, &mut msg);
        proof {
            if !f { assert(!file_ok(ns[k as int], fs[k as int])); }
            if !ok { let i = choose|i: int| 2 <= i < k && !#[trigger] file_ok(ns[i], fs[i]); assert(!file_ok(ns[i], fs[i])); }
        }
        ok = f && ok;
        if a > MAX_ASKS - n { over = true; } else { n += a; }
        k += 1;
    }
    if x_eq(args[0].as_slice(), b"pins") {
        proof { assert(b"pins"@.len() != b"check"@.len()); }
        return Verdict::Pins(pins);
    }
    if !x_eq(args[0].as_slice(), b"check") {
        push_all(&mut msg, b"usage: check|pins INDEX FILE..\n");
        return Verdict::Fail(msg);
    }
    let p = x_pinned(args, files, &pins, &mut msg);
    if !p { push_all(&mut msg, b"no current tools/textgate-pins.txt among the tracked files\n"); }
    let m = x_adapter(args, files, &mut msg);
    if over {
        push_all(&mut msg, b"more than MAX_ASKS (crates/textgate/src/asks.rs) places in the shipped crates make a buffer or a box, or push on a bare Vec: use byteq::room or CapVec, which count the bytes (the `ask` lines of tools/textgate-pins.txt)\n");
    }
    if !(ok && p && m && !over) { return Verdict::Fail(msg); }
    push_all(&mut msg, b"ok (");
    push_num(&mut msg, args.len() - 2);
    push_all(&mut msg, b" tracked files)\n");
    Verdict::Ok(msg)
}

} // verus!
