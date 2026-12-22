"""Uncalled-lemma gate (C30, docs/rca/2026-12-08-lemma-stale-premise.md). Usage: python3 -I tools/proof_callers.py ROOT [--print]

A proof fn no one calls is checked by Verus only against its own body: when a change elsewhere makes its `requires`
unsatisfiable, it still verifies (vacuously) and nothing notices until a caller arrives (H34F6: `lemma_pend_poll`
required the stream table unchanged across `poll_stream_events`, false since CONN-EVCAP). Verus cannot state "this
requires is satisfiable" in general, so the catch is structural: every `proof fn` in ROOT/crates/*/src/**.rs is called
from outside its own body, or is a non-vacuity witness (exempt by its name alone, `*_rejects`), or is
listed in tools/proof-uncalled.txt as `KEY<TAB>reason`. tools/rust_names.py settles which definition each call names
(docs/rca/2026-12-22-callers-bare-names.md: this gate used to match bare names, so a lemma passed when anything of its name was
used anywhere). A call it cannot settle counts for no definition: the message lists it, and writing the path or the
receiver's type settles it. A call of a trait's fn on a generic type calls the declaration and every impl (an impl has no
requires of its own); a call of one impl's fn calls that impl and the declaration, not the other impls. Fails if:
  - an uncalled proof fn is not listed;
  - a listed key has a caller now, or names no proof fn, or names more than one, or is listed twice, or has no reason;
  - the list has more than MAX_UNCALLED lines (lower it in the commit that deletes lines; raise it only with the
    lines that need it, for review).
KEY is `crate::name`, or `crate::module::path::name` (`..::Type::name`, `..::<Type as Trait>::name` in an impl) when the
crate has more than one proof fn of that name. Limits (carryover sc-proof-uncalled): a caller that is itself uncalled
counts, and so does one under #[cfg(test)]; a `*_rejects` lemma that witnesses no allowed_*err predicate is not noticed. The gate carries no guarantee; it puts each uncalled lemma in front of review.
--print lists the uncalled keys (not exempt) and exits 0.
"""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rust_names  # noqa: E402

MAX_UNCALLED = 100  # lower this in the commit that deletes lines


def die(msg):
    print('proof-callers: ' + msg, file=sys.stderr)
    sys.exit(1)


def scan(root):
    """({KEY of each uncalled proof fn: its unsettled calls}, {KEY: path of every proof fn}, {short key: paths})."""
    try:
        tree = rust_names.Tree(root)
        proofs = {}
        for d in tree.defs:
            if d.proof:
                proofs.setdefault(d.path, []).append(d)
        if not proofs:
            die('no proof fn found under %s/crates' % root)
        impls = {}
        for ds in proofs.values():
            for d in ds:
                t = tree.decl(d)
                if t and t is not d:
                    impls.setdefault(t.path, set()).add(d.path)
        of = {i: t for t, s in impls.items() for i in s}
        called, unsettled = set(), {}
        for c in tree.calls({d.name for ds in proofs.values() for d in ds}):
            own = {f.path for f in c.inside}
            for h in {h.path for h in c.hits} - own:
                if c.sure:
                    called |= {h, of.get(h, h)} | (impls.get(h, set()) - own if c.generic else set())
                else:
                    unsettled.setdefault(h, []).append('%s (%s)' % (c.where(), c.why))
    except rust_names.Fail as e:
        die(str(e))
    short = {}
    for p, ds in proofs.items():
        short.setdefault('%s::%s' % (ds[0].crate, ds[0].name), set()).add(p)
    keys = {(k if len(ps) == 1 else p): p for k, ps in short.items() for p in ps}
    return {k: unsettled.get(p, []) for k, p in keys.items() if p not in called and not p.endswith('_rejects')}, keys, short


def main(argv):
    if not argv or len(argv) > 2 or (len(argv) == 2 and argv[1] != '--print'):
        die('usage: proof_callers.py ROOT [--print]')
    root = argv[0]
    uncalled, keys, short = scan(root)
    if len(argv) == 2:
        print('\n'.join(sorted(uncalled)))
        return
    lst = os.path.join(root, 'tools', 'proof-uncalled.txt')
    try:
        lines = open(lst, encoding='utf-8').read().split('\n')
    except OSError as e:
        die('cannot read %s: %s' % (lst, e))
    listed, bad = {}, []
    for n, l in enumerate(lines, 1):
        if not l.strip() or l.startswith('#'):
            continue
        f, at = l.split('\t'), 'tools/proof-uncalled.txt:%d: ' % n
        if len(f) != 2 or not f[1].strip():
            bad.append(at + 'not `crate::name<TAB>reason`'); continue
        if f[0] in listed:
            bad.append(at + '%s listed twice' % f[0]); continue
        listed[f[0]] = n
        if f[0] not in keys and len(short.get(f[0], ())) > 1:
            bad.append(at + '%s names %d proof fns; write the path of the one meant: %s' % (f[0], len(short[f[0]]), ', '.join(sorted(short[f[0]]))))
        elif f[0] not in keys:
            bad.append(at + '%s names no proof fn (delete the line)' % f[0])
        elif f[0] not in uncalled:
            bad.append(at + '%s has a caller now (delete the line, lower MAX_UNCALLED)' % f[0])
    for k in sorted(set(uncalled) - set(listed)):
        u, more = uncalled[k], ''
        if u:
            more = ('; %d calls may mean it but the text does not settle which definition they name (write the path or the '
                    "receiver's type): %s" % (len(u), ', '.join(u[:3])))
        bad.append('%s: a proof fn with no caller (Verus checks its requires only at a call: call it, delete it, or list '
                   'it in tools/proof-uncalled.txt with why it stays)%s' % (k, more))
    if len(listed) > MAX_UNCALLED:
        bad.append('tools/proof-uncalled.txt has %d lines, more than MAX_UNCALLED = %d' % (len(listed), MAX_UNCALLED))
    if bad:
        die('\n'.join(bad))
    print('proof-callers: ok (%d proof fns, %d listed uncalled)' % (len(keys), len(listed)))


if __name__ == '__main__':
    main(sys.argv[1:])
