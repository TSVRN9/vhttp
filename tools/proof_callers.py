"""Uncalled-lemma gate (C30, docs/rca/2026-12-08-lemma-stale-premise.md). Usage: python3 -I tools/proof_callers.py ROOT [--print]

A proof fn no one calls is checked by Verus only against its own body: when a change elsewhere makes its `requires`
unsatisfiable, it still verifies (vacuously) and nothing notices until a caller arrives (H34F6: `lemma_pend_poll`
required the stream table unchanged across `poll_stream_events`, false since CONN-EVCAP). Verus cannot state "this
requires is satisfiable" in general, so the catch is structural: every `proof fn` in ROOT/crates/*/src/**.rs has a
caller (its name occurs in crates/ code, comments blanked, beyond its own definitions), or is a non-vacuity witness
(`*_rejects`, held to a mutant row by scripts/mutants.sh check), or is listed in tools/proof-uncalled.txt as
`crate::name<TAB>reason`. Fails if:
  - an uncalled proof fn is not listed;
  - a listed key has a caller now, or names no proof fn, or is listed twice, or has no reason;
  - the list has more than MAX_UNCALLED lines (lower it in the commit that deletes lines; raise it only with the
    lines that need it, for review).
Keys are crate-wide (`crate::name`): two proof fns of one name in a crate count as one, used if either is. Limits
(carryover sc-proof-uncalled): a name match is not a call (a same-named spec fn or local counts as a use), and a
caller that is itself uncalled counts. The gate carries no guarantee; it puts each uncalled lemma in front of review.
--print lists the uncalled keys (not exempt) and exits 0.
"""
import os
import re
import sys
from collections import Counter

MAX_UNCALLED = 244  # lower this in the commit that deletes lines
MAX_UNCALLED = 244  # lower this in the commit that deletes lines

DEF = re.compile(r'\bproof\s+fn\s+(\w+)')
TOK = re.compile(r'[A-Za-z_]\w*')


def die(msg):
    print('proof-callers: ' + msg, file=sys.stderr)
    sys.exit(1)


def blank(s):
    """s with comments and string literals replaced by spaces (newlines kept)."""
    out, i, n = [], 0, len(s)
    while i < n:
        if s.startswith('//', i):
            j = s.find('\n', i)
            j = n if j < 0 else j
            out.append(' ' * (j - i)); i = j
        elif s.startswith('/*', i):
            j = s.find('*/', i + 2)
            j = n if j < 0 else j + 2
            out.append(re.sub(r'[^\n]', ' ', s[i:j])); i = j
        elif s[i] == '"':
            j = i + 1
            while j < n and s[j] != '"':
                j += 2 if s[j] == '\\' else 1
            j = min(j + 1, n)
            out.append(re.sub(r'[^\n]', ' ', s[i:j])); i = j
        else:
            out.append(s[i]); i += 1
    return ''.join(out)


def scan(root):
    """(set of uncalled crate::name keys, set of all proof fn keys)."""
    base = os.path.join(root, 'crates')
    if not os.path.isdir(base):
        die('no crates/ under %s' % root)
    files = []
    for cr in sorted(os.listdir(base)):
        src = os.path.join(base, cr, 'src')
        for d, _, fs in os.walk(src):
            files += [(cr, os.path.join(d, f)) for f in sorted(fs) if f.endswith('.rs')]
    if not files:
        die('no .rs files under %s' % base)
    toks, ndef, keys = Counter(), Counter(), {}
    for cr, f in files:
        try:
            s = blank(open(f, encoding='utf-8').read())
        except (OSError, UnicodeDecodeError) as e:
            die('cannot read %s: %s' % (f, e))
        toks.update(TOK.findall(s))
        for m in DEF.finditer(s):
            ndef[m.group(1)] += 1
            keys.setdefault('%s::%s' % (cr, m.group(1)), m.group(1))
    if not keys:
        die('no proof fn found under %s' % base)
    uncalled = {k for k, nm in keys.items() if toks[nm] <= ndef[nm] and not nm.endswith('_rejects')}
    return uncalled, set(keys)


def main(argv):
    if not argv or len(argv) > 2 or (len(argv) == 2 and argv[1] != '--print'):
        die('usage: proof_callers.py ROOT [--print]')
    root = argv[0]
    uncalled, keys = scan(root)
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
        f = l.split('\t')
        if len(f) != 2 or not f[1].strip():
            bad.append('tools/proof-uncalled.txt:%d: not `crate::name<TAB>reason`' % n); continue
        if f[0] in listed:
            bad.append('tools/proof-uncalled.txt:%d: %s listed twice' % (n, f[0])); continue
        listed[f[0]] = n
        if f[0] not in keys:
            bad.append('tools/proof-uncalled.txt:%d: %s names no proof fn (delete the line)' % (n, f[0]))
        elif f[0] not in uncalled:
            bad.append('tools/proof-uncalled.txt:%d: %s has a caller now (delete the line, lower MAX_UNCALLED)' % (n, f[0]))
    for k in sorted(uncalled - set(listed)):
        bad.append('%s: a proof fn with no caller (Verus checks its requires only at a call: call it, delete it, or list '
                   'it in tools/proof-uncalled.txt with why it stays)' % k)
    if len(listed) > MAX_UNCALLED:
        bad.append('tools/proof-uncalled.txt has %d lines, more than MAX_UNCALLED = %d' % (len(listed), MAX_UNCALLED))
    if bad:
        die('\n'.join(bad))
    print('proof-callers: ok (%d proof fns, %d listed uncalled)' % (len(keys), len(listed)))


if __name__ == '__main__':
    main(sys.argv[1:])
