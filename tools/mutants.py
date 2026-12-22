# mutants.py: the parsing half of scripts/mutants.sh (C6 MUST ONLY TEST-PINNED). Run as python3 -I.
#   rows ROOT TSV PATCHDIR   validate the registry, print one tab-separated row per line (id crate module fn tests deps
#                            regex). A patch touches crates/<crate>/ and may touch crates/<d>/ for a path dependency <d>
#                            of <crate> (its [dependencies] in ROOT/crates/<crate>/Cargo.toml); deps lists those <d> (- if
#                            none), for run to check that each still verifies on its own with the patch. Every row's patch
#                            has a line `<id> <digest>` in mutants-changes.txt (next to TSV) whose digest is `changes` of
#                            the patch: its crates and changed lines, not its offsets, context or in-crate path, so
#                            regenerating a patch for moved lines, or re-pointing it at a moved fn's new file, keeps it, and a patch regenerated from a dirty tree, which absorbs the
#                            tree's other edits as extra hunks, fails (9b3 Task 12 fix round 2b; RCA
#                            docs/rca/2026-11-23-mutant-patch-absorbs-edit.md). A missing file or line fails, and so does a line
#                            whose id has no row (a stale pin; 9b3 final review B-M4)
#   changes PATCH            print that digest (after a deliberate review of the patch's changed lines)
#   types ROOT TSV PATCHDIR DIR TARGET   every patch, applied to ROOT's files as they are now, type-checks: `cargo check` (no
#                            Verus, so an error in ghost code alone is run's to find) of the rows' crates in a copy under
#                            DIR, target dir TARGET. Patches whose hunks do not overlap are checked together, and a batch
#                            that fails is halved until a single patch fails alone (docs/rca/2026-12-22-mutant-compile.md).
#                            DIR/ok holds the digest of the last input that passed; the same input again passes at once
#   clean BASE CRATE MOD FN  BASE.json (Verus --output-json --time-expanded) and BASE.log (its stderr): FN, and only FN,
#                            was checked, and it verified (>= 1 verified, 0 errors), no rlimit text. clean, killed and
#                            depok also require the JSON's verus object to match tools/verus-pin.txt (version, commit,
#                            toolchain prefix), the pin read next to this script
#   killed BASE CRATE MOD FN REGEX   (exit 3: the mutant does not compile, which is no kill)
#                            the mutant run checked only FN and FN failed for the stated reason: >= 1 error, REGEX
#                            (Python re, DOTALL) found in a postcondition, precondition, assertion or loop-invariant
#                            error block of BASE.log (KINDS), no rlimit text
#   depok BASE CRATE         BASE.json/BASE.log of a whole-crate run of CRATE (a patched dependency): one result object,
#                            the entire crate, >= 1 verified, 0 errors, no rlimit text
#   gate ROOT                the main gate, all read from ROOT's HEAD commit: HEAD:tools/mutants-last-run.txt names
#                            `tree` (see tree), HEAD:crates, HEAD:tools/mutants.tsv's blob, and every id of that tsv
#                            (no other) as `pass` with the blob of HEAD:tools/mutants/<id>.patch; its `#` line says
#                            `under Verus V;` with V the version of HEAD:tools/verus-pin.txt
#   same COMMITTED FRESH     the two run files are equal after dropping `#` lines (mutants.sh verify at main's tip: the
#                            committed file against a fresh run); else the differing lines. A missing file, or one
#                            with no run lines, fails
#   gate-branch ROOT         on a branch: nothing to demand while crates/, the root Cargo files and the registry equal the
#                            merge-base's, else `gate`
#   tree ROOT REV            sha256 of `git ls-tree REV -- Cargo.lock Cargo.toml crates rust-toolchain.toml` (all four needed)
#   allowed ROOT TSV         every allowed_*err / *_allowed_err spec fn under ROOT/crates is named by a row's fn or regex column,
#                            and no two have one name
#   assemble ROWS RES..      mutants.sh run's parallel workers: one `<id> pass|fail|nocompile <blob>` line per row of ROWS across the
#                            RES files, printed in ROWS order; a row with no line or two, a line for no row, or a malformed line fails
# Every mode exits 1 with a "mutants: ..." message on failure, and fails closed on a missing or empty input.
import difflib
import fcntl
import hashlib
import importlib.util
import json
import os
import re
import subprocess
import sys
import tomllib

# Verus 0.2026.10.04's wording; a failed loop invariant is a named proof obligation like an assertion
KINDS = ('error: postcondition not satisfied', 'error: precondition not satisfied', 'error: assertion failed',
         'error: invariant not satisfied before loop', 'error: invariant not satisfied at end of loop body')
COLS = ('id', 'crate', 'module', 'fn', 'tests', 'regex', 'origin')
PIN = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'verus-pin.txt')


def die(msg):
    print('mutants: ' + msg, file=sys.stderr)
    sys.exit(1)


def read(p):
    try:
        with open(p, encoding='utf-8') as f:
            return f.read()
    except OSError as e:
        die('cannot read %s: %s' % (p, e))


def path_deps(root, crate):
    """The crates/<d> dirs that ROOT/crates/<crate>/Cargo.toml names as path [dependencies] (dev-dependencies excluded)."""
    cdir = os.path.join(root, 'crates', crate)
    try:
        man = tomllib.loads(read(os.path.join(cdir, 'Cargo.toml')))
    except tomllib.TOMLDecodeError as e:
        die('%s/Cargo.toml: %s' % (cdir, e))
    out = set()
    for v in man.get('dependencies', {}).values():
        if isinstance(v, dict) and 'path' in v:
            d = os.path.normpath(os.path.join(cdir, v['path']))
            if os.path.dirname(d) == os.path.normpath(os.path.join(root, 'crates')):
                out.add(os.path.basename(d))
    return out


def changed(text):
    """A patch's crates and changed lines, in order: what the mutation is, without offsets, context or the file's path
    within its crate (owner 2026-12-03: a fn moved between modules keeps its mutants' digests)."""
    def crate(path):
        m = re.match(r'(?:b/)?crates/([^/]+)/', path)
        return 'crates/' + m.group(1) if m else path
    return [('F ' + crate(l[4:])) if l.startswith('+++ ') else l for l in text.split('\n')
            if l.startswith('+++ ') or (l[:1] in ('+', '-') and not l.startswith('--- '))]


def digest(text):
    return hashlib.sha256('\n'.join(changed(text)).encode()).hexdigest()[:16]


def rows(root, tsv, pdir):
    out, ids = [], set()
    cf = os.path.join(os.path.dirname(tsv), 'mutants-changes.txt')
    rec = {}
    for n, line in enumerate(read(cf).split('\n'), 1):
        if not line.strip() or line.startswith('#'):
            continue
        f = line.split()
        if len(f) != 2 or f[0] in rec or not re.fullmatch(r'[0-9a-f]{16}', f[1]):
            die('%s:%d: want `<id> <16 hex digits>`, each id once' % (cf, n))
        rec[f[0]] = f[1]
    for n, line in enumerate(read(tsv).split('\n'), 1):
        if not line.strip() or line.startswith('#'):
            continue
        f = line.split('\t')
        if len(f) != len(COLS) or any(not x.strip() for x in f):
            die('%s:%d: want %d non-empty tab-separated fields (%s)' % (tsv, n, len(COLS), ' '.join(COLS)))
        i, crate, mod, fn, tests, rx, _ = f
        if not re.fullmatch(r'[A-Za-z0-9][A-Za-z0-9_.-]*', i):
            die('%s:%d: bad id %r' % (tsv, n, i))
        if i in ids:
            die('%s:%d: duplicate id %s' % (tsv, n, i))
        ids.add(i)
        if not re.fullmatch(r'[a-z0-9_]+', crate) or not re.fullmatch(r'[a-z0-9_]+(::[a-z0-9_]+)*', mod):
            die('%s:%d: bad crate or module' % (tsv, n))
        if not re.fullmatch(r'[A-Za-z0-9_]+(::[A-Za-z0-9_]+)*', fn):
            die('%s:%d: fn %r must be a plain path (no wildcard: one fn per row)' % (tsv, n, fn))
        if tests != '-' and not all(re.fullmatch(r'([a-z0-9_]+/)?[a-z0-9_]+:[A-Za-z0-9_]+', t) for t in tests.split(',')):
            die('%s:%d: tests must be - or [package/]target:name[,..] (package defaults to the row\'s crate)' % (tsv, n))
        try:
            re.compile(rx, re.S)
        except re.error as e:
            die('%s:%d: regex does not compile: %s' % (tsv, n, e))
        if re.search(rx, 'rlimit', re.S | re.I):
            die('%s:%d: regex matches the word rlimit (an rlimit failure is not a kill)' % (tsv, n))
        p = os.path.join(pdir, i + '.patch')
        text = read(p)
        files = re.findall(r'^(?:---|\+\+\+) (\S+)', text, re.M)
        if not re.search(r'^@@ ', text, re.M) or not files:
            die('%s: no hunk' % p)
        deps, pd = set(), None
        for x in files:
            if x == '/dev/null' or re.match(r'[ab]/crates/%s/' % re.escape(crate), x):
                continue
            m = re.match(r'[ab]/crates/([a-z0-9_]+)/', x)
            pd = path_deps(root, crate) if pd is None else pd
            if not m or m.group(1) not in pd:
                die('%s: touches %s, outside crates/%s/ and its path dependencies (%s): the row verifies only those'
                    % (p, x, crate, ' '.join(sorted(pd)) or 'none'))
            deps.add(m.group(1))
        if i not in rec:
            die('%s: no line for %s: review the patch\'s changed lines, then add `%s <python3 -I tools/mutants.py changes %s>`'
                % (cf, i, i, p))
        if digest(text) != rec[i]:
            die('%s: its changed lines differ from the ones recorded in %s (%s). Regenerating a patch for moved lines keeps '
                'them; a patch regenerated from a dirty tree absorbs that tree\'s other edits. Its changed lines now:\n%s'
                % (p, cf, rec[i], '\n'.join(changed(text))))
        out.append((i, crate, mod, fn, tests, ','.join(sorted(deps)) or '-', rx))
    if not out:
        die('%s has no rows' % tsv)
    stale = sorted(set(rec) - ids)
    if stale:
        die('%s: a line for %s, which has no row in %s (delete the line with its row)' % (cf, ' '.join(stale), tsv))
    have = sorted(x[:-6] for x in os.listdir(pdir) if x.endswith('.patch'))
    orphans = sorted(set(have) - ids)
    if orphans:
        die('patch without a row: %s' % ' '.join(orphans))
    for r in out:
        print('\t'.join(r))


def hunks(path):
    """A patch's hunks as (file, first old line index, end index, old lines, new lines)."""
    out, f = [], None
    for l in read(path).split('\n'):
        m = re.match(r'@@ -(\d+)(?:,(\d+))? \+', l)
        if l.startswith('+++ '):
            f = re.sub(r'^b/', '', l[4:].split('\t')[0])
        elif m:
            n = int(m.group(2) or 1)
            a = int(m.group(1)) - (n > 0)
            out.append((f, a, a + n, [], []))
        elif out and l[:1] in (' ', '-', '+') and not l.startswith('--- '):
            if l[0] != '+': out[-1][3].append(l[1:])
            if l[0] != '-': out[-1][4].append(l[1:])
    return out


def types(root, tsv, pdir, wd, target):
    ids = [f[:2] for f in (l.split('\t') for l in read(tsv).split('\n') if l.strip() and not l.startswith('#'))]
    if not ids:
        die('%s has no rows' % tsv)
    os.makedirs(wd, exist_ok=True)
    lock = open(os.path.join(wd, 'lock'), 'w')
    fcntl.flock(lock, fcntl.LOCK_EX)
    paths = sorted(p for p in git(root, 'ls-files', '-z', '-co', '--exclude-standard', '--', '.cargo', *TREE_PATHS).split('\0')
                   if p and os.path.isfile(os.path.join(root, p)))
    src = {p: open(os.path.join(root, p), 'rb').read() for p in paths}
    pat = {i: hunks(os.path.join(pdir, i + '.patch')) for i, _ in ids}
    key = hashlib.sha256(repr((sorted(src.items()), sorted(pat.items()), ids, read(os.path.abspath(__file__)))).encode()).hexdigest()
    ok, ws = os.path.join(wd, 'ok'), os.path.join(wd, 'ws')
    if os.path.exists(ok) and read(ok) == key:
        print('mutants: types: these patches on this tree already type-checked')
        return

    def put(p, data):
        f = os.path.join(ws, p)
        os.makedirs(os.path.dirname(f), exist_ok=True)
        if not os.path.exists(f) or open(f, 'rb').read() != data:  # an unchanged file keeps its time, so cargo rebuilds less
            with open(f, 'wb') as o:
                o.write(data)
    for d, _, fs in os.walk(ws):  # what the last run left and this tree lacks
        for f in fs:
            if os.path.relpath(os.path.join(d, f), ws) not in src:
                os.remove(os.path.join(d, f))
    for p, d in src.items():
        put(p, d)
    dirty, runs = set(), 0
    env = dict(os.environ, CARGO_TARGET_DIR=target)

    def check(batch):
        """cargo's error text for the tree with the batch's patches, or None."""
        nonlocal dirty, runs
        for p in dirty:
            put(p, src[p])
        dirty, runs = set(), runs + 1
        by = {}
        for i in batch:
            for h in pat[i]:
                by.setdefault(h[0], []).append(h)
        for p, hs in by.items():
            t = src[p].decode('utf-8').split('\n') if p in src else die('%s: a patch creates or deletes it, which types cannot check' % p)
            for _, a, b, old, new in sorted(hs, key=lambda h: h[1], reverse=True):
                if t[a:b] != old:
                    die('%s:%d: a hunk does not apply exactly' % (p, a + 1))
                t[a:b] = new
            put(p, '\n'.join(t).encode('utf-8'))
            dirty.add(p)
        c = subprocess.run(['cargo', 'check', '--locked', '-q'] + [x for n in sorted({n for _, n in ids}) for x in ('-p', n)],
                           cwd=ws, env=env, stdin=subprocess.DEVNULL, capture_output=True, text=True)
        return None if c.returncode == 0 else c.stderr[max(0, c.stderr.find('\nerror')):].strip()[:2000]

    batches = []
    for i, _ in ids:
        for b in batches:
            if all(h[0] != g[0] or h[2] <= g[1] or g[2] <= h[1] for h in pat[i] for j in b for g in pat[j]):
                b.append(i)
                break
        else:
            batches.append([i])
    bad, tree_ok = [], False
    while batches:
        b = batches.pop(0)
        e = check(b)
        if e is None:
            continue
        if not tree_ok:
            t = check([])
            if t is not None:
                die('types: the tree does not type-check with no patch at all:\n%s' % t)
            tree_ok = True
        if len(b) > 1:
            batches[:0] = [b[:len(b) // 2], b[len(b) // 2:]]
        else:
            bad.append('%s.patch applies but does not compile (rebuild it):\n%s' % (b[0], e))
    if bad:
        die('\n'.join(bad))
    with open(ok, 'w') as f:
        f.write(key)
    print('mutants: types ok (%d patches type-check, %d cargo check runs)' % (len(ids), runs))


def pin_of(text, where):
    """The version, commit and toolchain lines of a tools/verus-pin.txt text."""
    try:
        p = dict(l.split(' ', 1) for l in text.split('\n') if l)
    except ValueError:
        die('%s: a line without a space' % where)
    if not all(p.get(k) for k in ('version', 'commit', 'toolchain')):
        die('%s lacks a version, commit or toolchain line' % where)
    return p


def pinned(base, o):
    """The Verus that wrote BASE.json is the pinned one: VERUS_HOME is env-overridable and falls back to PATH."""
    p, v = pin_of(read(PIN), PIN), o.get('verus')
    if not isinstance(v, dict):
        die('%s.json: no verus object (which Verus ran is unknown)' % base)
    for k in ('version', 'commit'):
        if v.get(k) != p[k]:
            die('%s.json: verus.%s is %r, the pin says %r' % (base, k, v.get(k), p[k]))
    if not str(v.get('toolchain')).startswith(p['toolchain'] + '-'):
        die('%s.json: verus.toolchain is %r, the pin says %s-*' % (base, v.get('toolchain'), p['toolchain']))


def results(base):
    """The JSON objects of BASE.json, Verus's --output-json stdout."""
    raw, dec, objs, i = read(base + '.json'), json.JSONDecoder(), [], 0
    while True:
        j = raw.find('{', i)
        if j < 0:
            break
        try:
            o, e = dec.raw_decode(raw[j:])
        except ValueError:
            die('%s.json: unreadable JSON at offset %d' % (base, j))
        objs.append(o)
        i = j + e
    return objs


def scan(base, crate, mod, fn):
    """BASE.json is Verus's --output-json --time-expanded stdout, BASE.log its stderr. Returns (log text, verified,
    errors, success of FN's row); FN must be the only fn Verus spent rlimit on."""
    fqn = '%s::%s::%s' % (crate, mod, fn)
    objs = results(base)
    if len(objs) != 1 or not isinstance(objs[0].get('verification-results'), dict):
        die('%s.json: %d Verus result objects, want 1 (a cached build, a compile error or a crash verifies nothing)'
            % (base, len(objs)))
    pinned(base, objs[0])
    vr = objs[0]['verification-results']
    if vr.get('encountered-vir-error') is not False or vr.get('is-verifying-entire-crate') is not False:
        die('%s.json: a VIR error, or not a --verify-function run: %s' % (base, vr))
    rows = [e for m in objs[0].get('times-ms', {}).get('smt', {}).get('smt-run-module-times', [])
            for e in m.get('function-breakdown', [])]
    ran = sorted({e.get('function') for e in rows if e.get('rlimit', 0) > 0 or e.get('success') is not True})
    # Verus names a method by its type's module, a prefix of the module of the impl block that --verify-only-module takes
    # (conn::tls's `impl Connection` is quic::conn::Connection::..): accept the fn under any non-empty prefix of MOD, or, for
    # an `impl T` in a sibling of T's file (h3s_pump's `impl H3ServerG` is quic::h3s_glue::H3ServerG::..), under a top-level
    # module whose file declares T.
    parts = mod.split('::')
    names = ['%s::%s::%s' % (crate, '::'.join(parts[:k]), fn) for k in range(1, len(parts) + 1)]
    if len(ran) == 1 and '::' in fn:
        got = ran[0].split('::')
        src = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), 'crates', crate, 'src', got[1] + '.rs')
        if len(got) == 4 and os.path.isfile(src) and re.search(
                r'^pub(?:\([a-z]+\))? (?:struct|enum) %s\b' % re.escape(fn.split('::')[0]), open(src, encoding='utf-8').read(), re.M):
            names.append('%s::%s::%s' % (crate, got[1], fn))
    if len(ran) != 1 or ran[0] not in names:
        die('%s.json: Verus checked %s, want exactly %s (wrong or ambiguous fn name)' % (base, ran or 'no fn', fqn))
    fqn = ran[0]
    text = read(base + '.log')
    if re.search('rlimit', text, re.I):
        die('%s.log: rlimit text (an rlimit failure is not a kill, and the clean run must not hit it)' % base)
    ok = all(e.get('success') is True for e in rows if e.get('function') == fqn)
    return text, vr.get('verified'), vr.get('errors'), ok


def compile_error(base):
    """Why BASE's run stopped at the compiler, or None: a rustc error code in the log (Verus prints none for a failed proof), a
    VIR error, or no result object at all."""
    m = re.search(r'^error\[E\d+\].*', read(base + '.log'), re.M)
    if m:
        return m.group(0)
    objs = [o.get('verification-results') for o in results(base)]
    if not objs:
        m = re.search(r'^error.*', read(base + '.log'), re.M)
        return m.group(0) if m else 'no Verus result object'
    return 'a VIR error' if any(isinstance(o, dict) and o.get('encountered-vir-error') is True for o in objs) else None


def clean(base, crate, mod, fn):
    _, ok, bad, good = scan(base, crate, mod, fn)
    if not isinstance(ok, int) or ok < 1 or bad != 0 or not good:
        die('%s: unmutated %s::%s gives %s verified, %s errors (want >= 1, 0)' % (base, mod, fn, ok, bad))


def killed(base, crate, mod, fn, rx):
    ce = compile_error(base)
    if ce:
        print('mutants: %s: the mutant does not compile, which is no kill (rebuild the patch): %s' % (base, ce), file=sys.stderr)
        sys.exit(3)
    text, _, bad, good = scan(base, crate, mod, fn)
    if not isinstance(bad, int) or bad < 1 or good:
        die('%s: the mutant still verifies %s::%s (%s errors)' % (base, mod, fn, bad))
    blocks = re.split(r'\n(?=error)', text)
    if not any(b.split('\n', 1)[0].strip() in KINDS and re.search(rx, b, re.S) for b in blocks):
        die('%s.log: %d errors, but no postcondition/precondition/assertion/invariant block matches %r' % (base, bad, rx))


def depok(base, crate):
    """A patched dependency still verifies on its own: else a patch breaking its proof would pass as a kill in the
    dependent crate."""
    objs = results(base)
    if len(objs) != 1 or not isinstance(objs[0].get('verification-results'), dict):
        die('%s.json: %d Verus result objects, want 1 (the dependency %s was not verified)' % (base, len(objs), crate))
    pinned(base, objs[0])
    vr = objs[0]['verification-results']
    if vr.get('encountered-vir-error') is not False or vr.get('is-verifying-entire-crate') is not True:
        die('%s.json: a VIR error, or not a whole-crate run of %s: %s' % (base, crate, vr))
    if re.search('rlimit', read(base + '.log'), re.I):
        die('%s.log: rlimit text in the patched dependency %s' % (base, crate))
    ok, bad = vr.get('verified'), vr.get('errors')
    if not isinstance(ok, int) or ok < 1 or bad != 0:
        die('the patched dependency %s does not verify on its own (%s verified, %s errors; %s.log)' % (crate, ok, bad, base))


def git(root, *args):
    r = subprocess.run(['git', '-C', root] + list(args), capture_output=True, text=True)
    if r.returncode != 0:
        die('git %s failed: %s' % (' '.join(args), r.stderr.strip()))
    return r.stdout


TREE_PATHS = ('Cargo.lock', 'Cargo.toml', 'crates', 'rust-toolchain.toml')


def tree(root, rev):
    """One hash for what a mutant run depends on: crates/ and the root Cargo.toml, Cargo.lock, rust-toolchain.toml."""
    ls = git(root, 'ls-tree', rev, '--', *TREE_PATHS)
    names = sorted(l.split('\t', 1)[1] for l in ls.split('\n') if l)
    if names != sorted(TREE_PATHS):
        die('%s lacks %s (the run tree hash covers all of them)' % (rev, ' '.join(sorted(set(TREE_PATHS) - set(names)))))
    return hashlib.sha256(ls.encode()).hexdigest()


def gate(root):
    """Every commit at main's tip: the committed run file names this commit's tree."""
    want_tree = tree(root, 'HEAD')
    tsv = git(root, 'show', 'HEAD:tools/mutants.tsv')
    want = [l.split('\t')[0] for l in tsv.split('\n') if l.strip() and not l.startswith('#')]
    if not want:
        die('HEAD:tools/mutants.tsv has no rows')
    run = 'HEAD:tools/mutants-last-run.txt'
    raw = git(root, 'show', run).split('\n')
    pv = pin_of(git(root, 'show', 'HEAD:tools/verus-pin.txt'), 'HEAD:tools/verus-pin.txt')['version']
    named = [m.group(1) for m in (re.search(r' under Verus (\S+);', l) for l in raw if l.startswith('#')) if m]
    if named != [pv]:
        die('%s names Verus %s, the pin says %s (re-run `scripts/mutants.sh run` under the pinned Verus)'
            % (run, ' '.join(named) or 'none', pv))
    lines = [l for l in raw if l and not l.startswith('#')]
    keys = ('crates', 'tree', 'tsv')
    head = dict(l.split(' ', 1) for l in lines if l.split(' ', 1)[0] in keys)
    if head.get('tree') != want_tree or head.get('crates') != git(root, 'rev-parse', 'HEAD:crates').strip():
        die('%s is stale: it names tree %s, this commit has %s (crates/ or the root Cargo.toml, Cargo.lock, '
            'rust-toolchain.toml differ from the run). Merge main into the branch, run `scripts/mutants.sh run`, '
            'commit the file, then merge --no-ff' % (run, head.get('tree'), want_tree))
    if head.get('tsv') != git(root, 'rev-parse', 'HEAD:tools/mutants.tsv').strip():
        die('%s was written for another tools/mutants.tsv (re-run `scripts/mutants.sh run`)' % run)
    got = {}
    for l in lines:
        f = l.split(' ')
        if f[0] in keys:
            continue
        if len(f) != 3 or f[0] in got:
            die('%s: bad or duplicate line %r' % (run, l))
        got[f[0]] = (f[1], f[2])
    if sorted(got) != sorted(want) or len(want) != len(set(want)):
        die('%s ids differ from the registry: missing %s, extra %s' % (
            run, ' '.join(sorted(set(want) - set(got))) or '-', ' '.join(sorted(set(got) - set(want))) or '-'))
    for i in want:
        st, h = got[i]
        if st != 'pass':
            die('%s: %s did not pass (%s)' % (run, i, st))
        if h != git(root, 'rev-parse', 'HEAD:tools/mutants/%s.patch' % i).strip():
            die('%s: %s was run with another patch (re-run `scripts/mutants.sh run`)' % (run, i))
    print('mutants: last run passes: %d mutants on tree %s' % (len(want), want_tree))


def gate_branch(root):
    """On a branch: nothing to demand while crates/, the root Cargo files and the registry equal the merge-base's (the
    committed run file still describes them); once any differs, the full gate, so a stale run file shows before the merge."""
    mb = git(root, 'merge-base', 'HEAD', 'main').strip()
    same = tree(root, 'HEAD') == tree(root, mb) and git(root, 'diff', '--name-only', mb, 'HEAD', '--', 'tools/mutants.tsv', 'tools/mutants').strip() == ''
    if same:
        print('mutants: branch tree and registry equal the merge-base\'s: the committed run file still stands')
    else:
        gate(root)


def same(a, b):
    """The committed run file and a fresh run's agree line for line, `#` lines (the date) aside."""
    x, y = ([l for l in read(p).split('\n') if l and not l.startswith('#')] for p in (a, b))
    if not x or not y:
        die('%s has no run lines (the run did not happen)' % (a if not x else b))
    if x != y:
        die('%s and %s differ:\n%s' % (a, b, '\n'.join(difflib.unified_diff(x, y, a, b, lineterm='', n=0))))


def assemble(rows_file, *res):
    """The parallel run's result lines (`<id> pass|fail|nocompile <blob>`, from the RES files of its workers), one per row of
    ROWS_FILE, printed in row order: a row with no line or two, or a line for no row, fails."""
    ids = [l.split('\t', 1)[0] for l in read(rows_file).split('\n') if l]
    got = {}
    for p in res:
        for l in read(p).split('\n'):
            if not l:
                continue
            w = l.split(' ')
            if len(w) != 3 or w[1] not in ('pass', 'fail', 'nocompile'):
                die('%s: malformed result line %r' % (p, l))
            if w[0] in got:
                die('%s has two result lines' % w[0])
            got[w[0]] = l
    extra = sorted(set(got) - set(ids))
    if extra:
        die('result lines for no row: %s' % ' '.join(extra))
    miss = [i for i in ids if i not in got]
    if miss:
        die('no result line for %s (a worker stopped early)' % ' '.join(miss))
    print('\n'.join(got[i] for i in ids))


def allowed(root, tsv):
    """Every allowed_*err / *_allowed_err spec fn under ROOT/crates (tools/acceptance.py's scanner) is named, as a whole
    word, in some row's fn or regex column (not origin): a new acceptance predicate needs a mutant."""
    sys.dont_write_bytecode = True  # no tools/__pycache__ in the caller's tree
    spec = importlib.util.spec_from_file_location('acceptance', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'acceptance.py'))
    acc = importlib.util.module_from_spec(spec)
    try:
        spec.loader.exec_module(acc)
        found = sorted({(f, n) for f, n, _ in acc.scan(root)[1]})
    except (ValueError, OSError) as e:
        die('cannot scan crates/ for allowed_*err predicates: %s' % e)
    names = [n for _, n in found]
    twice = sorted({n for n in names if names.count(n) > 1})
    if twice:
        die('two allowed predicates of one name (a row naming it, and an ensures calling it, could mean either: rename one): %s'
            % ', '.join('%s in %s' % (n, f) for f, n in found if n in twice))
    # fn and regex columns only: a name in the free-text origin column is a comment, not a mutant of the predicate
    text = '\n'.join(' '.join(f[3:6:2]) for f in (l.split('\t') for l in read(tsv).split('\n') if l.strip() and not l.startswith('#')))
    bare = [n for n in names if not re.search(r'(?<![A-Za-z0-9_])%s(?![A-Za-z0-9_])' % re.escape(n), text)]
    if bare:
        die('allowed predicate with no mutant row (name it in a row\'s fn or regex column): %s' % ' '.join(bare))
    print('mutants: %d allowed predicates, each named by a row' % len(names))


def main(a):
    if a[:1] == ['rows'] and len(a) == 4:
        rows(a[1], a[2], a[3])
    elif a[:1] == ['types'] and len(a) == 6:
        types(*a[1:])
    elif a[:1] == ['depok'] and len(a) == 3:
        depok(a[1], a[2])
    elif a[:1] == ['clean'] and len(a) == 5:
        clean(*a[1:])
    elif a[:1] == ['killed'] and len(a) == 6:
        killed(*a[1:])
    elif a[:1] == ['gate'] and len(a) == 2:
        gate(a[1])
    elif a[:1] == ['gate-branch'] and len(a) == 2:
        gate_branch(a[1])
    elif a[:1] == ['same'] and len(a) == 3:
        same(a[1], a[2])
    elif a[:1] == ['tree'] and len(a) == 3:
        print(tree(a[1], a[2]))
    elif a[:1] == ['assemble'] and len(a) >= 3:
        assemble(*a[1:])
    elif a[:1] == ['changes'] and len(a) == 2:
        print(digest(read(a[1])))
    elif a[:1] == ['allowed'] and len(a) == 3:
        allowed(a[1], a[2])
    else:
        die('usage: see the header of tools/mutants.py')


main(sys.argv[1:])
