"""Carryover gate (C3; audit F3, F18, F19). Usage: python3 -I tools/carryovers.py check ROOT
Reads ROOT/docs/roadmap.md (the table `| id | title | status | order | plan / merge |`), ROOT/docs/carryovers.tsv
(header `#id<TAB>owner<TAB>status<TAB>evidence<TAB>source<TAB>text`) and ROOT/TRUSTED.md, and fails unless:
- every tsv row has exactly the 6 header columns, none empty; ids are unique; every owner is a roadmap id;
- status is open (evidence `-`) or closed, and a closed row's evidence resolves: `fn:N` (`fn N` in a tracked .rs file under
  crates/ or tools/ct-fixtures/, never a gate-demos fixture; the only one of that name, or `fn:crate::module::Type::N`, the path tools/rust_names.py
  reads off crates/*/src, `<Type as Trait>::N` in an impl of a trait, generic arguments left out), `test:N` (the same, with `#[test]` above the fn), `doc:PATH`
  (a tracked path), `commit:SHA` (an ancestor of HEAD: a commit only another local branch holds is in no fresh clone);
- no `merged` phase owns an open row, and no TRUSTED.md row names a merged phase (the phase merged without its work);
- a `merged` phase's plan / merge cell names a commit that is an ancestor of HEAD, and every first-parent merge commit of
  HEAD whose subject is `Merge phase-<id>` or `Merge branch 'phase-<id>'` names a roadmap phase that is `merged`
  (`phase-<id>-<lane>`, a lane's integration merge, needs only its phase on the roadmap; git's `.. into <branch>` for a
  branch other than main, a sync into a lane, is skipped);
- every TRUSTED.md table row has 4 cells and its last cell is `never (<reason>)` or starts with roadmap ids (every id
  before the first `(`);
- no tracked `docs/rca/*.md` Evidence bullet (its line and indented continuation lines), TRUSTED.md, docs/requirements.md
  or crates/**/*.rs line cites `.worktrees/`, `.superpowers/`, `/tmp/` or a `vt-*-evidence` dir (untracked evidence);
- every carryover id a comment (`//` to the line's end, or `/*` to `*/`, across lines) of a tracked crates/*/src .rs
  file cites is a row of the tsv, and an open one (9b3 Task 12; the class of 9b3 Task 11 review I1: a site citing a
  missing or closed row passed every gate). An id is a token `<prefix>-<word>[-<word>..]`, the longest one, whose prefix
  is one before the first `-` of a tsv id. A token that is a tsv id is always checked. The prefixes in PROSE also begin
  English words or other names (x-coordinate, cost-root, ct-declassify, RFC 3986's path-absolute, the TRUSTED.md row kind, docs/master-theorem.md; `ct` since the
  phase-9b4 merge brought row ct-drop-capvec), so an unknown token of theirs fails only after the cue `carryover`,
  `carryovers` or `carryover:`, directly or later in a list (`carryovers a, b and x-c`).
  This is a docs-integrity check, not a cost guarantee.
- every `mutant:ID` in a tracked docs/**/*.md, TRUSTED.md or the tsv (how a plan or a ruling names a mutation: docs/conventions.md, "Planned
  mutations") is `<roadmap id>-<name>`, and is a row of tools/mutants.tsv or named by an open tsv row; a closed row's must be a row of
  the registry. So a planned mutation left out of the registry keeps its row open, and no phase merges with an open row.
A missing file, an empty table or tsv, or a git error fails. Row deletion and un-merging are checked by scripts/carryovers.sh."""
import os, re, subprocess, sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import rust_names  # noqa: E402

HEADER = ['#id', 'owner', 'status', 'evidence', 'source', 'text']
STATUSES = {'merged', 'in progress', 'planned', 'unplanned'}
UNTRACKED = re.compile(r'\.worktrees/|\.superpowers/|/tmp/|vt-[^/\s`]*-evidence')
EVIDENCE_LINE = re.compile(r'^\s*- \*\*Evidence(:\*\*|\*\*:)')
NAME = re.compile(r'^[A-Za-z_][A-Za-z0-9_]*$')
PATH = re.compile(r'^(?:\w+::)+(?:<\w+ as \w+>::)?\w+$')
COMMENT = re.compile(r'//[^\n]*')
PROSE = {'x', 'cost', 'ct', 'master', 'path'}
MUTANT = re.compile(r'\bmutant:([A-Za-z0-9][A-Za-z0-9_.-]*[A-Za-z0-9])')
# the cue before a PROSE-prefixed id: `carryover`, `carryovers` or `carryover:`, then ids in a list (`a, b and c`)
CUE = re.compile(r'carryovers?\s*:?\s*(?:`?[A-Za-z0-9-]+`?\s*(?:,|\band\b|\bor\b)\s*)*`?$')


class Fail(Exception):
    pass


def git(root, *a):
    p = subprocess.run(['git', '-C', root] + list(a), capture_output=True)
    if p.returncode:
        raise Fail('git %s failed: %s' % (' '.join(a), p.stderr.decode(errors='replace').strip()))
    return p.stdout.decode('utf-8')


def is_ancestor(root, sha):
    """Whether sha names a commit in HEAD's history."""
    return subprocess.run(['git', '-C', root, 'merge-base', '--is-ancestor', sha, 'HEAD'], capture_output=True).returncode == 0


def read(root, rel):
    try:
        return open(os.path.join(root, rel), encoding='utf-8').read()
    except OSError as e:
        raise Fail('cannot read %s: %s' % (rel, e))


def cells(line):
    return [c.strip() for c in line.strip().strip('|').split('|')]


def roadmap(root):
    lines = read(root, 'docs/roadmap.md').splitlines()
    start = [i for i, l in enumerate(lines) if cells(l) == ['id', 'title', 'status', 'order', 'plan / merge']]
    if len(start) != 1:
        raise Fail('docs/roadmap.md: expected one table header `| id | title | status | order | plan / merge |`, found %d' % len(start))
    phases, cell = {}, {}
    for l in lines[start[0] + 1:]:
        if not l.startswith('|'):
            break
        c = cells(l)
        if set(''.join(c)) <= set('-: '):
            continue
        if len(c) != 5 or not c[0]:
            raise Fail('docs/roadmap.md: a table row without 5 cells: %r' % l)
        if c[0] in phases:
            raise Fail('docs/roadmap.md: phase %s listed twice' % c[0])
        if c[2] not in STATUSES:
            raise Fail('docs/roadmap.md: phase %s has status %r (one of: %s)' % (c[0], c[2], ', '.join(sorted(STATUSES))))
        phases[c[0]] = c[2]
        cell[c[0]] = c[4]
    if not phases:
        raise Fail('docs/roadmap.md: the phase table has no rows')
    return phases, cell


def rs_text(root, tracked):
    """Every tracked .rs file under crates/ or tools/ct-fixtures/, joined: where `fn:` and `test:` names resolve."""
    return COMMENT.sub('', '\n'.join(read(root, p) for p in sorted(tracked) if p.endswith('.rs') and p.startswith(('crates/', 'tools/ct-fixtures/'))))


def fn_found(text, kind, name):
    """How many `fn NAME` text has; for kind `test`, with `#[test]` (and other attributes) above it."""
    pat = r'fn %s\b(?<=\bfn %s)' % (re.escape(name), re.escape(name))  # a literal first, so `re` can skip to it: 25x faster
    if kind == 'test':
        pat = r'#\[test\]\s*(?:#\[[^\]\n]*\]\s*)*(?:pub(?:\([^)]*\))?\s+)?' + pat
    return len(re.findall(pat, text))


def paths(root):
    """The path of every fn of crates/*/src, generic arguments left out."""
    out = {}
    try:
        for d in rust_names.Tree(root).defs:
            p, n = d.path, 1
            while n:
                p, n = re.subn(r'(?<=\w)<[^<>]*>', '', p)
            out[p] = out.get(p, 0) + 1
    except rust_names.Fail as e:
        raise Fail(str(e))
    return out


def not_found(kind, name):
    return 'no %s`fn %s` in a tracked .rs file under crates/ or tools/ct-fixtures/' % ('#[test] ' if kind == 'test' else '', name)


def check(root):
    tracked = set(git(root, 'ls-files', '-z').split('\0')) - {''}
    if not tracked:
        raise Fail('git ls-files lists nothing in %s' % root)
    phases, merge_cell = roadmap(root)
    for pid, st in sorted(phases.items()):
        if st == 'merged' and not any(is_ancestor(root, sha) for sha in re.findall(r'\b[0-9a-f]{7,40}\b', merge_cell[pid])):
            raise Fail('docs/roadmap.md: phase %s is merged but its plan / merge cell names no commit that is an ancestor of HEAD' % pid)
    for l in git(root, 'log', '--first-parent', '--merges', '--format=%h %s', 'HEAD').splitlines():
        # a parenthetical (`Merge phase-sc (65e471bb) into phase-sc-x`) may stand between the branch and `into`
        m = re.match(r"^(\S+) Merge (?:branch ')?phase-([0-9A-Za-z-]+)'?(?: \([^)]*\))?(?: into (\S+))?", l)
        if not m:
            continue
        # git's default subject for a sync into a lane branch (`Merge branch 'phase-sc' into phase-sc-fct`) says nothing
        # about main
        if m.group(3) and m.group(3) != 'main':
            continue
        name = m.group(2)
        pid = name if name in phases else max((p for p in phases if name.startswith(p + '-')), key=len, default=None)
        if pid is None:
            raise Fail('merge %s merges phase-%s, which names no phase of docs/roadmap.md' % (m.group(1), name))
        # a lane of a phase (`phase-<pid>-<lane>`, an integration merge) needs its phase on the roadmap, not merged;
        # the phase's own branch merged (`phase-<pid>`) says the phase is merged
        if name == pid and phases[pid] != 'merged':
            raise Fail('merge %s merges phase-%s, but docs/roadmap.md says %s is %s' % (m.group(1), name, pid, phases[pid]))
    fns = by_path = None

    rows = read(root, 'docs/carryovers.tsv').split('\n')
    if rows and rows[-1] == '':
        rows.pop()
    if not rows or rows[0].split('\t') != HEADER:
        raise Fail('docs/carryovers.tsv: the first line must be the header %r' % '\t'.join(HEADER))
    if len(rows) == 1:
        raise Fail('docs/carryovers.tsv has no rows')
    ids, n_open, status_of = set(), 0, {}
    for i, l in enumerate(rows[1:], 2):
        f = l.split('\t')
        if len(f) != 6 or not all(x.strip() for x in f):
            raise Fail('docs/carryovers.tsv:%d: expected 6 non-empty tab-separated columns, got %d: %r' % (i, len(f), l))
        rid, owner, status, ev = f[:4]
        if rid in ids:
            raise Fail('docs/carryovers.tsv:%d: duplicate id %s' % (i, rid))
        ids.add(rid)
        status_of[rid] = status
        if owner not in phases:
            raise Fail('docs/carryovers.tsv:%d: %s: owner %s is not a phase of docs/roadmap.md' % (i, rid, owner))
        if status == 'open':
            n_open += 1
            if ev != '-':
                raise Fail('docs/carryovers.tsv:%d: %s is open but names evidence %s' % (i, rid, ev))
            if phases[owner] == 'merged':
                raise Fail('docs/carryovers.tsv:%d: %s is open but its owner %s is merged (close it with evidence or move it to an open phase)' % (i, rid, owner))
            continue
        if status != 'closed':
            raise Fail('docs/carryovers.tsv:%d: %s: status %r is neither open nor closed' % (i, rid, status))
        kind, _, val = ev.partition(':')
        if kind in ('test', 'fn'):
            if kind == 'fn' and PATH.match(val):
                by_path = by_path or paths(root)
                if by_path.get(val, 0) != 1:
                    raise Fail('docs/carryovers.tsv:%d: %s: evidence %s: %d fns of crates/*/src have that path' % (i, rid, ev, by_path.get(val, 0)))
                continue
            if not NAME.match(val):
                raise Fail('docs/carryovers.tsv:%d: %s: %s is not a fn name' % (i, rid, ev))
            if fns is None:
                fns = rs_text(root, tracked)
            n = fn_found(fns, kind, val)
            if n != 1:
                raise Fail('docs/carryovers.tsv:%d: %s: evidence %s: %s' % (i, rid, ev, '%d fns have that name (write its path, fn:crate::module::name)' % n if n else not_found(kind, val)))
        elif kind == 'doc':
            if val not in tracked:
                raise Fail('docs/carryovers.tsv:%d: %s: evidence %s is not a tracked path' % (i, rid, ev))
        elif kind == 'commit':
            if not re.match(r'^[0-9a-f]{7,40}$', val) or not is_ancestor(root, val):
                raise Fail('docs/carryovers.tsv:%d: %s: evidence %s is not a commit in HEAD\'s history' % (i, rid, ev))
        else:
            raise Fail('docs/carryovers.tsv:%d: %s: evidence %r is not test:, fn:, doc: or commit:' % (i, rid, ev))

    named = [(rid, f'docs/carryovers.tsv: {rid}', m) for rid, l in ((l.split('\t')[0], l) for l in rows[1:]) for m in MUTANT.findall(l)]
    owed = {m for rid, _, m in named if status_of[rid] == 'open'}
    named += [(None, '%s:%d' % (f, i), m) for f in sorted(tracked) if f == 'TRUSTED.md' or (f.startswith('docs/') and f.endswith('.md'))
              for i, l in enumerate(read(root, f).splitlines(), 1) for m in MUTANT.findall(l)]
    have = {l.split('\t')[0] for l in read(root, 'tools/mutants.tsv').split('\n') if l and l[0] != '#'} if named else set()
    for rid, where, m in named:
        if not any(m.startswith(p + '-') for p in phases):
            raise Fail('%s: mutant:%s does not start with a roadmap id and `-`' % (where, m))
        if m not in have and (status_of.get(rid) == 'closed' or m not in owed):
            raise Fail('%s: mutant:%s is no row of tools/mutants.tsv%s' % (where, m, '' if rid else ', nor named by an open row of docs/carryovers.tsv'))

    trows, head = 0, None
    for i, l in enumerate(read(root, 'TRUSTED.md').splitlines(), 1):
        if not l.startswith('|'):
            head = None
            continue
        c = cells(l)
        if c[:1] == ['Item']:
            head = len(c)
            continue
        if head is None or set(''.join(c)) <= set('-: '):
            continue
        if len(c) != 4:
            raise Fail('TRUSTED.md:%d: a trusted-items row with %d cells, not 4' % (i, len(c)))
        trows += 1
        last = c[3]
        if re.match(r'^never \(.*\S.*\)$', last):
            continue
        toks = [t for t in re.split(r'[,\s]+', last.split('(')[0]) if t]
        if not toks or any(t not in phases for t in toks):
            raise Fail('TRUSTED.md:%d: the removal cell %r starts with neither roadmap ids nor `never (` and a reason' % (i, last))
        for t in toks:
            if phases[t] == 'merged':
                raise Fail('TRUSTED.md:%d: the removal cell names %s, which is merged and did not remove the row' % (i, t))
    if not trows:
        raise Fail('TRUSTED.md: no trusted-items table rows (a `| Item | ...` header and rows)')

    scan = [f for f in sorted(tracked) if (f.startswith('docs/rca/') and f.endswith('.md') and '/' not in f[9:])
            or f in ('TRUSTED.md', 'docs/requirements.md') or (f.startswith('crates/') and f.endswith('.rs'))]
    for f in scan:
        rca, ev = f.startswith('docs/rca/'), False
        for i, l in enumerate(read(root, f).splitlines(), 1):
            if rca:  # an Evidence bullet and its indented continuation lines
                ev = bool(EVIDENCE_LINE.match(l)) or (ev and l[:1] in (' ', '\t') and bool(l.strip()))
                if not ev:
                    continue
            m = UNTRACKED.search(l)
            if m:
                raise Fail('%s:%d cites %r, an untracked path: cite a test, a mutant id with `scripts/mutants.sh run`, a gate demo or a commit' % (f, i, m.group(0)))
    prefixes = sorted({i.split('-')[0] for i in ids if '-' in i[1:]})
    if prefixes:
        cite = re.compile(r'(?<![A-Za-z0-9_-])((%s)-[A-Za-z0-9]+(?:-[A-Za-z0-9]+)*)' % '|'.join(map(re.escape, prefixes)))
        for f in sorted(tracked):
            if not (re.match(r'^crates/[^/]+/src/', f) and f.endswith('.rs')):
                continue
            block = False
            for i, l in enumerate(read(root, f).splitlines(), 1):
                for com in comments(l, block):
                    block = com.endswith('\0')
                    for m in cite.finditer(com):
                        t = m.group(1)
                        if t not in status_of and m.group(2) in PROSE and not CUE.search(com[:m.start()]):
                            continue
                        # a link to an area's own page, which is there, is no row's id
                        if com[:m.start()].endswith('docs/areas/') and 'docs/areas/%s.md' % t in tracked:
                            continue
                        check_cited(f, i, t, status_of)
        # the reasons of the CT driver's pinned lists (taint.txt's `# reason`s and the manifests' comments): a reason
        # citing a closed row says a gap is open that is not (docs/rca/2026-12-08-taint-reason-stale.md)
        for f in sorted(tracked):
            if not (f.startswith('tools/ct-driver/') and f.endswith('.txt')):
                continue
            for i, l in enumerate(read(root, f).splitlines(), 1):
                h = l.find('#')
                if h < 0:
                    continue
                com = l[h:]
                for m in cite.finditer(com):
                    t = m.group(1)
                    if t not in status_of and m.group(2) in PROSE and not CUE.search(com[:m.start()]):
                        continue
                    check_cited(f, i, t, status_of)
    print('carryovers: %d rows (%d open), roadmap %d phases, ok' % (len(ids), n_open, len(phases)))


def comments(l, block):
    """The comment texts of line l: `//` to the end, `/*` to `*/`; `block` is true when l starts inside a `/*`. A
    comment still open at the line's end is returned with a trailing NUL, which tells the caller the next line starts
    inside it."""
    out, pos = [], 0
    while True:
        if block:
            e = l.find('*/', pos)
            if e < 0:
                out.append(l[pos:] + '\0')
                return out
            out.append(l[pos:e])
            pos, block = e + 2, False
            continue
        a, b = l.find('//', pos), l.find('/*', pos)
        if a >= 0 and (b < 0 or a < b):
            out.append(l[a:])
            return out
        if b < 0:
            return out
        pos, block = b + 2, True


def check_cited(f, i, t, status_of):
    if t not in status_of:
        raise Fail('%s:%d cites carryover %s, which docs/carryovers.tsv does not have' % (f, i, t))
    if status_of[t] != 'open':
        raise Fail('%s:%d cites carryover %s, a closed row: cite the open row that owns the work, or drop the citation' % (f, i, t))


if __name__ == '__main__':
    if len(sys.argv) != 3 or sys.argv[1] != 'check':
        print('usage: carryovers.py check ROOT', file=sys.stderr); sys.exit(1)
    try:
        check(sys.argv[2])
    except Fail as e:
        print('carryovers: %s' % e, file=sys.stderr); sys.exit(1)
