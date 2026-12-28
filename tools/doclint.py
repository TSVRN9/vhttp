"""Stale-text gate (C2; carryover cat-C2). Usage: python3 -I tools/doclint.py ROOT
What a document names must exist. In TRUSTED.md, docs/requirements.md and the audit records (docs/*audit*.md, docs/rca/*audit*.md):
- a backticked identifier (`f`, `T::f`, `m::T::f()`): each part is a word of a tracked file under crates/, tools/, scripts/ or .cargo/,
  or of a root Cargo or toolchain file;
- a path with a directory (`crates/x/src/y.rs`, or its end, `x/y.rs`), backticked or before a `:LINE`: a tracked file or directory;
- `path:LINE` (a bare file name too): some tracked file of that name has that line, and in TRUSTED.md the line is not blank.
An audit record speaks of the tree it was written on, so what the current tree lacks may stand in a commit that touched the
record or that its title names. A backticked `PATH steps=N` in TRUSTED.md is a `pass PATH steps=N` line of
tools/ct-driver/expected-steps.txt, which scripts/ct-check.sh pins to the run. tools/doclint-allow.txt (`DOC<TAB>TOKEN<TAB>reason`) lists what is not of this repo: a dependency's
file, a generated file, a word of object code. An entry the document does not need fails. Not checked: whether the words around a
name are still true, and a name in a longer code span. A missing document, an empty one's names, or a git error fails."""
import os
import re
import subprocess
import sys

IDENT = re.compile(r'[A-Za-z_]\w*(?:::[A-Za-z_]\w*)*(?:\(\))?')
PATH = re.compile(r'\.?[\w-][\w.-]*(?:/[\w.-]+)+/?')
LINE = re.compile(r'(?<![\w/.-])((?:[\w.-]+/)*[\w-][\w.-]*\.(?:rs|py|sh|toml|md|txt|tsv)):(\d+)')
CODE = ('crates/', 'tools/', 'scripts/', '.cargo/', 'Cargo.', 'rust-toolchain')
ALLOW = 'tools/doclint-allow.txt'
STEPS = re.compile(r'`([\w:]+ steps=\d+)`')
PINS = 'tools/ct-driver/expected-steps.txt'


class Fail(Exception):
    pass


def git(root, *a, ok=(0,)):
    p = subprocess.run(['git', '-C', root] + list(a), capture_output=True)
    if p.returncode not in ok:
        raise Fail('git %s failed: %s' % (a[0], p.stderr.decode(errors='replace').strip()))
    return p.stdout.decode('utf-8', errors='replace')


def names(text):
    """The document's (kind, token) pairs, in order, each once."""
    out = []
    for t in re.findall(r'`([^`\n]+)`', text):
        if IDENT.fullmatch(t):
            out.append(('identifier', t))
        elif PATH.fullmatch(t):
            out.append(('path', t))
    out += [('line', '%s:%s' % m) for m in LINE.findall(text)]
    return list(dict.fromkeys(out))


class Tree:
    """The files of a commit, or of the index with the working tree's text."""
    def __init__(self, root, rev=None):
        self.root, self.rev = root, rev
        ls = git(root, 'ls-tree', '-rz', '--name-only', rev) if rev else git(root, 'ls-files', '-z')
        self.files = [f for f in ls.split('\0') if f]
        if not self.files:
            raise Fail('no file in %s' % (rev or 'the index'))
        self.ends = {}
        for f in self.files:
            p = f.split('/')
            for i in range(len(p)):
                for j in range(i + 1, len(p) + 1):
                    self.ends.setdefault('/'.join(p[i:j]), set()).add(f)

    def text(self, f):
        if self.rev:
            return git(self.root, 'show', '%s:%s' % (self.rev, f))
        try:
            return open(os.path.join(self.root, f), encoding='utf-8', errors='replace').read()
        except OSError as e:
            raise Fail('cannot read %s: %s' % (f, e))

    def words(self, want):
        """Those of the words WANT that a code file holds."""
        if self.rev:
            have = git(self.root, 'grep', '-howE', '|'.join(sorted(want)), self.rev, '--', *[c + '*' for c in CODE], ok=(0, 1))
            return want & set(have.split('\n'))
        return want & {w for f in self.files if f.startswith(CODE) and f != ALLOW for w in re.findall(r'\w+', self.text(f))}

    def missing(self, toks, blank_ok):
        want = {w for k, t in toks if k == 'identifier' for w in re.findall(r'\w+', t)}
        have = self.words(want) if want else set()
        out = []
        for k, t in toks:
            if k == 'identifier':
                ok = all(w in have for w in re.findall(r'\w+', t))
            elif k == 'path':
                ok = t.strip('/') in self.ends
            else:
                p, n = t.rsplit(':', 1)
                ls = [self.text(f).split('\n') for f in self.ends.get(p, ()) if f.endswith(p)]
                ok = any(0 < int(n) <= len(l) and (blank_ok or l[int(n) - 1].strip()) for l in ls)
            if not ok:
                out.append((k, t))
        return out


def main(root):
    now = Tree(root)
    audits = [f for f in now.files if re.fullmatch(r'docs/(?:rca/)?[^/]*audit[^/]*\.md', f)]
    if not audits:
        raise Fail('no audit record under docs/')
    allow = {}
    for i, l in enumerate(now.text(ALLOW).split('\n'), 1):
        if l.strip() and not l.startswith('#'):
            f = l.split('\t')
            if len(f) != 3 or not all(x.strip() for x in f) or tuple(f[:2]) in allow:
                raise Fail('%s:%d: not a new `DOC<TAB>TOKEN<TAB>reason`: %r' % (ALLOW, i, l))
            allow[tuple(f[:2])] = i
    bad, total = [], 0
    for d in ['TRUSTED.md', 'docs/requirements.md'] + audits:
        text = now.text(d)
        toks = names(text)
        if not toks:
            raise Fail('%s names nothing (is it empty?)' % d)
        total += len(toks)
        miss = now.missing(toks, d != 'TRUSTED.md')
        need = {t for _, t in miss}
        for k in [k for k in allow if k[0] == d and k[1] in need]:
            del allow[k]
            miss = [m for m in miss if m[1] != k[1]]
        if d in audits and miss:
            title = re.findall(r'\b[0-9a-f]{7,40}\b', text.split('\n', 1)[0])
            for rev in title + git(root, 'log', '--format=%H', '--', d).split():
                miss = Tree(root, rev).missing(miss, True) if miss else miss
        bad += ['%s: %s `%s` is not in the tree' % (d, k, t) for k, t in miss]
    quoted = STEPS.findall(now.text('TRUSTED.md'))
    if quoted:
        pins = {' '.join([f[2], f[3]]) for f in (l.split() for l in now.text(PINS).split('\n')) if len(f) == 4 and f[1] == 'pass'}
        bad += ['TRUSTED.md: `%s` is not pinned in %s' % (q, PINS) for q in quoted if q not in pins]
    bad += ['%s:%d: %s does not need %r (drop the line)' % (ALLOW, i, d, t) for (d, t), i in sorted(allow.items(), key=lambda x: x[1])]
    if bad:
        raise Fail('\n'.join(bad))
    print('doclint: %d names in %d documents, ok' % (total, len(audits) + 2))


if __name__ == '__main__':
    try:
        if len(sys.argv) != 2:
            raise Fail('usage: doclint.py ROOT')
        main(sys.argv[1])
    except Fail as e:
        print('doclint: %s' % e, file=sys.stderr)
        sys.exit(1)
