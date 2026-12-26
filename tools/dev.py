# dev.py: scripts/dev.sh. NOT a gate and vouches for nothing: every proof outside the targets is assumed.
# All it writes is under ~/.cache/devfast/<hash of the worktree>/ (DEVFAST_HOME overrides ~/.cache/devfast), which no gate reads:
#   parsed/  one scan per source file        ws/     the crates with bodies cut, built once as the targets' dependencies
#   run/C/   the slice of crate C            plain/  `cargo check`'s target dir, on the real tree
# A cut copy refuses to compile without `--cfg devfast`, so no other command can build or verify one.
import fcntl, hashlib, json, os, pickle, re, shutil, signal, subprocess, sys, tempfile, time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
sys.dont_write_bytecode = True
import dev_strip

ROOT = os.path.dirname(HERE)
BASE = os.path.realpath(os.environ.get('DEVFAST_HOME') or os.path.expanduser('~/.cache/devfast'))
HOME = os.path.join(BASE, hashlib.sha256(ROOT.encode()).hexdigest()[:12])
CAP = 8000000
USERS = 60  # a changed contract with more users than this is NOT PROVED: only the nearest are followed
# an axiom outside any fn: Verus takes the size on faith (--no-cheating refuses it, and this run has no such flag)
GLOBAL = r'\bglobal\s+(?:size_of|layout)\b'
HOLE = r'\b(?:assume|admit)\s*\(|\bexternal_body\b|\bassume_specification\b'
GUARD = '#[cfg(not(devfast))] compile_error!("scripts/dev.sh made this copy: its proofs are cut out");'
SEP = '__VERUS_DRIVER_ARGS_SEP__'
T0 = time.time()


def die(m, code=1):
    print('dev: %s' % m, file=sys.stderr)
    sys.exit(code)


def read(p):
    with open(p, encoding='utf-8') as f:
        return f.read()


def put(p, t):
    """Write T to P unless it is there already (cargo and the next run then see no change)."""
    try:
        if read(p) == t:
            return
    except OSError:
        os.makedirs(os.path.dirname(p), exist_ok=True)
    with open(p, 'w', encoding='utf-8') as f:
        f.write(t)


def sync(d, texts):
    """Make D hold exactly TEXTS ({relative path: text})."""
    for r, _, fs in os.walk(d):
        for f in fs:
            p = os.path.join(r, f)
            if os.path.relpath(p, d) not in texts:
                os.remove(p)
    for p, t in texts.items():
        put(os.path.join(d, p), t)


TOOL = hashlib.sha256(read(dev_strip.__file__).encode()).hexdigest()[:12]


def scan(t):
    b = dev_strip.bare(t)
    try:
        return t, b, dev_strip.parse(b)
    except (dev_strip.Odd, KeyError, IndexError):
        return t, t, None  # a file the scanner cannot follow is kept whole; teach dev_strip.parse if one is slow


def load(crate):
    """{path in the repo: (text, bare text, parsed)} of the crate's sources; the scan is cached by mtime and size."""
    out = {}
    for r, _, fs in os.walk(os.path.join(ROOT, 'crates', crate, 'src')):
        for f in sorted(fs):
            p = os.path.join(r, f)
            rel = os.path.relpath(p, ROOT)
            if not f.endswith('.rs'):
                out[rel] = (read(p), '', None)
                continue
            st = os.stat(p)
            c = os.path.join(HOME, 'parsed', rel.replace('/', '+'))
            try:
                with open(c, 'rb') as h:
                    k, v = pickle.load(h)
            except (OSError, EOFError, pickle.UnpicklingError):
                k = None
            if k != (TOOL, st.st_mtime_ns, st.st_size):
                v = scan(read(p))
                os.makedirs(os.path.dirname(c), exist_ok=True)
                with open(c, 'wb') as h:
                    pickle.dump(((TOOL, st.st_mtime_ns, st.st_size), v), h, 5)
            out[rel] = v
    return out


def modof(rel):
    m = re.sub(r'\.rs$', '', rel.split('/src/', 1)[1]).split('/')
    if m[-1] == 'mod' or m == ['lib']:
        m.pop()
    return m


def git(*a):
    r = subprocess.run(['git', '-C', ROOT, *a], capture_output=True, text=True)
    return r.stdout if r.returncode == 0 else None


def changed():
    """{path: names, or None for the whole file} of the items whose code differs from HEAD's, and [names of changed contracts and
    definitions]. A change outside every named item (an import, a `broadcast use`, an impl's head) can reach any proof in the file."""
    want, said, trait = {}, [], set()
    new = (git('ls-files', '-z', '--others', '--exclude-standard', 'crates') or '').split('\0')
    for rel in (git('diff', '-z', '--name-only', '--no-renames', 'HEAD', '--', 'crates') or '').split('\0') + new:
        if not re.match(r'crates/[^/]+/src/.*\.rs$', rel) or not os.path.exists(os.path.join(ROOT, rel)):
            continue
        old = git('show', 'HEAD:' + rel)
        now = scan(read(os.path.join(ROOT, rel)))
        was = scan(old) if old is not None else None
        if was is None or was[2] is None or now[2] is None:
            want[rel] = None
            continue

        def table(v):
            d = {}
            for x in dev_strip.walk(v[2][0]):
                if x.name and x.kids is None and x.kind != 'buse':
                    n = '%s::%s' % (x.of[0], x.name) if x.of else x.name
                    d[n] = d.get(n, ()) + ((' '.join(v[1][x.a:x.body or x.b].split()), ' '.join(v[1][x.a:x.b].split()), x.body is None),)
                    if x.method == 'trait':
                        trait.add(n)
            return d

        def rest(v):
            out, at = [], 0
            for x in dev_strip.walk(v[2][0]):
                if x.name and x.kids is None and x.kind != 'buse':
                    out.append(v[1][at:x.a])
                    at = x.b
            return ''.join(out + [v[1][at:]]).split()
        a, b = table(was), table(now)
        if was[1].split() == now[1].split():
            continue  # comments and layout only
        want[rel] = {n for n in b if a.get(n) != b[n]} if rest(was) == rest(now) else None
        said += sorted(n for n in a if [y[0] for y in a[n]] != [y[0] for y in b.get(n, ())])
    return want, said, trait


def users(want, said, trait):
    """Add to WANT the fns that rest on SAID (changed contracts and definitions): those naming one, those naming a spec fn that
    does, and so on; and the impls of a changed fn of a trait (TRAIT). Return the names with too many users to follow."""
    many, crates = [], sorted({p.split('/')[1] for p in want})
    fs = [(p, v[1], x, set(re.findall(r'\w+', v[1][x.a:x.b]))) for c in crates for p, v in load(c).items() if v[2] is not None
          for x in dev_strip.walk(v[2][0]) if x.kind == 'fn' and 'cfg(test)' not in x.attrs]
    for n in said:
        todo, seen, hit = [n.split('::')[-1]], set(), {}
        while todo and len(hit) <= USERS:
            w = todo.pop(0)
            if w in seen:
                continue
            seen.add(w)
            for p, t, x, ids in fs:
                if w not in ids or x.name == w and not (n in trait and x.method == 'timpl') and len(re.findall(r'\b%s\b' % w, t[x.a:x.b])) < 2:
                    continue
                if id(x) not in hit:
                    hit[id(x)] = p, x
                    if x.spec:
                        todo.append(x.name)
        if len(hit) > USERS:
            many.append(n)
        for p, x in list(hit.values())[:USERS]:  # the nearest first
            if want.get(p, 0) is not None:
                want.setdefault(p, set()).add('%s::%s' % (x.of[0], x.name) if x.of else x.name)
    return many


def targets(args):
    want = {}
    for t in args:
        if t.endswith('.rs'):
            rel, fn = os.path.relpath(os.path.abspath(t), ROOT), None
        else:
            w = t.split('/')
            if len(w) not in (2, 3):
                die('bad target %s (CRATE/MOD, CRATE/MOD/FN or a .rs file)' % t, 2)
            base = os.path.join('crates', w[0], 'src', *([] if w[1] == 'lib' else w[1].split('::')))
            rel = next((r for r in (base + '.rs', base + '/mod.rs', base + '/lib.rs') if os.path.isfile(os.path.join(ROOT, r))), None)
            fn = w[2] if len(w) == 3 else None
        if not rel or not re.match(r'crates/[^/]+/src/', rel) or not os.path.isfile(os.path.join(ROOT, rel)):
            die('no module for %s' % t, 2)
        if fn is None or want.get(rel, 0) is None:
            want[rel] = None
        else:
            ps = scan(read(os.path.join(ROOT, rel)))[2]
            if ps is not None and not any(x.kind == 'fn' and dev_strip.hits(x, {fn}) for x in dev_strip.walk(ps[0])):
                die('no fn %s in %s' % (fn, rel), 2)
            want.setdefault(rel, set()).add(fn)
    return want


def verus_home():
    v = re.search(r'^version (\S+)', read(os.path.join(ROOT, 'tools/verus-pin.txt')), re.M).group(1)
    return os.environ.get('VERUS_HOME') or os.path.expanduser('~/.local/opt/verus/%s/verus-x86-linux' % v)


def deps(crate, files, env):
    """Build CRATE's dependencies from their cut copies, and return {name: .rmeta} of every crate built. A body edit in one changes nothing here."""
    man = {c: read(os.path.join(ROOT, 'crates', c, 'Cargo.toml')) for c in sorted(os.listdir(os.path.join(ROOT, 'crates')))}
    direct = lambda c: re.findall(r'^(\w+) = \{ path = "\.\./', man[c].split('[dev-dependencies]')[0], re.M)
    need, todo = set(), direct(crate)
    while todo:
        c = todo.pop()
        if c not in need:
            need.add(c)
            todo += direct(c)
    ws = os.path.join(HOME, 'ws')
    plain = lambda t: re.sub(r'(?ms)^\[(dev-dependencies|\[?(example|test|bench|bin)\]?)\]\n.*?(?=^\[|\Z)', '', t)
    texts = {}
    for c in sorted(need):
        texts['crates/%s/Cargo.toml' % c] = plain(man[c])
        fs = files.get(c) or load(c)
        files[c] = fs
        for p, t in dev_strip.cut(fs, {}, False).items():
            texts[p] = t + (GUARD if p.endswith('/src/lib.rs') else '')
    name = 'dev_' + crate
    texts['crates/%s/Cargo.toml' % name] = re.sub(r'(?m)^name = .*', 'name = "%s"' % name, plain(man[crate]), count=1)
    texts['crates/%s/src/lib.rs' % name] = '#![allow(unused_imports)]\nuse vstd::prelude::*;\n'
    top = {'Cargo.toml': '[workspace]\nmembers = ["crates/*"]\nresolver = "2"\n', 'Cargo.lock': read(os.path.join(ROOT, 'Cargo.lock')),
           'rust-toolchain.toml': read(os.path.join(ROOT, 'rust-toolchain.toml')), '.cargo/config.toml': read(os.path.join(ROOT, '.cargo/config.toml'))}
    vf = subprocess.run([os.path.join(ROOT, 'scripts/verus-features.sh'), crate], capture_output=True, text=True)
    if vf.returncode:
        die(vf.stderr.strip())
    vf = [name if w == crate else w for w in vf.stdout.split()]
    key = hashlib.sha256(json.dumps([texts, top, vf, env['PATH'].split(':')[0]], sort_keys=True).encode()).hexdigest()
    stamp = os.path.join(HOME, 'deps-%s.json' % crate)
    try:
        k, got = json.loads(read(stamp))
        if k == key and all(os.path.exists(p) for p in got.values()):
            return got
    except (OSError, ValueError):
        pass
    print('dev: building the dependencies of %s (their interfaces changed, or first use)' % crate, flush=True)
    for d in os.listdir(os.path.join(ws, 'crates')) if os.path.isdir(os.path.join(ws, 'crates')) else ():
        if d not in need and d != name:
            shutil.rmtree(os.path.join(ws, 'crates', d))
    sync(os.path.join(ws, 'crates'), {k[7:]: v for k, v in texts.items()})
    for p, t in top.items():
        put(os.path.join(ws, p), t)
    if not os.path.isdir(ws + '/target'):  # vstd, vest_lib and the macros from another worktree's copy, if there is one
        for o in sorted(os.listdir(BASE)):
            if os.path.join(BASE, o) != HOME and os.path.isdir(os.path.join(BASE, o, 'ws/target/verus-partial')):
                with open(os.path.join(BASE, o, 'lock'), 'a') as h:
                    try:
                        fcntl.flock(h, fcntl.LOCK_EX | fcntl.LOCK_NB)
                    except OSError:
                        continue  # in use, perhaps half written
                    subprocess.run(['cp', '-a', '--reflink=auto', os.path.join(BASE, o, 'ws/target'), ws + '/target'])
                    break
    for o in os.listdir(BASE):  # the copies of worktrees that are gone (after they could seed this one)
        r = os.path.join(BASE, o, 'root')
        if os.path.exists(r) and not os.path.isdir(read(r)):
            shutil.rmtree(os.path.join(BASE, o), ignore_errors=True)
    e = dict(env, RUSTFLAGS='--cfg devfast --cap-lints allow', CARGO_TARGET_DIR=ws + '/target')
    r = subprocess.run(vrun() + ['cargo', 'verus', 'focus', *vf, '--offline', '--message-format=json'], cwd='%s/crates/%s' % (ws, name), env=e,
                       capture_output=True, text=True)
    got = {}
    for l in r.stdout.splitlines():
        if l.startswith('{"reason":"compiler-artifact"'):
            o = json.loads(l)
            for f in o['filenames']:
                if f.endswith('.rmeta'):
                    got[o['target']['name'].replace('-', '_')] = f
        elif l.startswith('{"reason":"compiler-message"'):
            m = json.loads(l)['message']
            if m['level'] == 'error':
                print(m['rendered'], file=sys.stderr)
    if r.returncode:
        die('the dependencies do not build\n' + r.stderr[-1500:])
    got = {k: v for k, v in got.items() if k != name}
    with open(stamp, 'w') as f:
        json.dump([key, got], f)
    return got


def vrun():
    # the pool of short module checks is picked by this word in vrun's arguments
    v = os.path.expanduser('~/.cache/vgate/vrun')
    return [v, 'env', 'DEVFAST= --verify-only-module '] if os.access(v, os.X_OK) else []


def stop(p):
    try:
        os.killpg(p.pid, signal.SIGKILL)
    except ProcessLookupError:
        pass
    p.wait()


def chosen(files, want, p):
    """The items of target P that are kept whole."""
    return [x for x in dev_strip.walk(files[p][2][0]) if x.kids is None and (want[p] is None or dev_strip.hits(x, want[p]))]


def verify(crate, files, want, ext, env, slice, plain, idle=()):
    """One Verus run over CRATE's targets. Returns (exit code or None if the plain check failed first, results, diagnostics)."""
    run = os.path.join(HOME, 'run', crate)
    texts = dev_strip.cut(files, want, slice)
    for n in idle:
        for p in want:
            texts[p] = re.sub(r'\bhide\(\s*(?:\w+\s*::\s*)*%s\s*\)\s*;' % re.escape(n), lambda m: re.sub(r'\S', ' ', m.group()), texts[p])
    lib = 'crates/%s/src/lib.rs' % crate
    texts[lib] += GUARD
    man = 'crates/%s/Cargo.toml' % crate
    texts[man] = read(os.path.join(ROOT, man))
    sync(run, texts)
    mods = set()
    for p in want:
        mods |= {'::'.join(modof(p) + x.mod) for x in chosen(files, want, p) if x.kind == 'fn'} if files[p][2] else {'::'.join(modof(p))}
    a = ['--smt-option', 'smt.random_seed=' + str(int(os.environ.get('SEED', '0'))), '--rlimit', '4', '--no-lifetime', '--output-json', '--time-expanded', '--multiple-errors', '8', '--triggers-mode', 'silent']
    if all(n is not None for n in want.values()) and sum(map(len, want.values())) <= 3:
        a.append('--expand-errors')  # each failed condition split into its parts: slow when many fns fail
    for m in sorted(mods):
        a += ['--verify-only-module', m] if m else ['--verify-root']
    if not mods:  # only types, constants or imports: Verus refuses a module without a fn
        a.append('--no-verify')
    # the leading space in the ARGS_FOR name below is cargo-verus's own
    ident = '%s-0.1.0-%s' % (crate, hashlib.sha256(os.path.join(run, man).encode()).hexdigest()[:12])
    e = dict(env, CARGO_PKG_NAME=crate, CARGO_CRATE_NAME=crate, CARGO_PKG_VERSION='0.1.0', CARGO_MANIFEST_DIR=os.path.join(run, 'crates', crate),
             CARGO_MANIFEST_PATH=os.path.join(run, man), CARGO_PRIMARY_PACKAGE='1', __VERUS_DRIVER_VIA_CARGO__='1')
    e['__VERUS_DRIVER_VERIFY_' + ident] = '1'
    e[' __VERUS_DRIVER_ARGS_FOR_' + ident] = ''.join(SEP + x for d in sorted(k for k, v in ext.items() if os.path.exists(v[:-5] + 'vir')) + [crate] for x in ('--VIA-CARGO', 'import-dep-if-present=' + d)) \
        + ''.join(SEP + x for x in a)
    own = [l.split()[1] for l in read(os.path.join(ROOT, 'tools/verus-features.txt')).splitlines() if l.startswith(crate + ' ')]
    rustc = subprocess.run(['rustup', 'which', 'rustc'], cwd=ROOT, capture_output=True, text=True).stdout.strip()
    e['LD_LIBRARY_PATH'] = os.path.join(os.path.dirname(os.path.dirname(rustc)), 'lib')
    dd = os.path.dirname(next(iter(ext.values())))
    cmd = vrun() + [os.path.join(env['PATH'].split(':')[0], 'rust_verify'), rustc, '--crate-name', crate, '--edition=2021', lib, '--crate-type', 'lib',
                    '--emit=metadata', '--out-dir', os.path.join(HOME, 'out'), '-L', 'dependency=' + dd, '--cap-lints', 'allow', '--cfg', 'devfast']
    for f in own:
        cmd += ['--cfg', 'feature="%s"' % f]
    for k, v in sorted(ext.items()):
        if not re.search(r'^%s = ' % k, texts[man], re.M):
            continue
        cmd += ['--extern', '%s=%s' % (k, v)]
    os.makedirs(os.path.join(HOME, 'out'), exist_ok=True)
    with open(os.path.join(HOME, 'out/json'), 'w+') as so, open(os.path.join(HOME, 'out/err'), 'w+') as se:
        p = subprocess.Popen(cmd, cwd=run, env=e, stdout=so, stderr=se, start_new_session=True)
        try:
            while p.poll() is None:
                if plain.poll():
                    stop(p)
                    return None, [], ''
                time.sleep(0.05)
        except BaseException:
            stop(p)
            raise
        so.seek(0)
        se.seek(0)
        raw, err = so.read(), se.read()
    objs, i, dec = [], raw.find('{'), json.JSONDecoder()
    while i >= 0:
        o, n = dec.raw_decode(raw[i:])
        objs.append(o)
        i = raw.find('{', i + n)
    return p.returncode, [o for o in objs if isinstance(o.get('verification-results'), dict)], err


def show(err):
    """The diagnostics without vrun's line and Verus's progress notes; each (its text, its file)."""
    err = re.sub(r'(?m)^(?:vrun: |note: verifying module).*\n?', '', err)  # by line: a Verus panic is printed right after one
    for b in re.split(r'\n(?=(?:error|warning|note)\b)', '\n' + err):
        b = b.strip('\n')
        if b and not re.match(r'error: aborting due to|error: could not compile|note: recommendation not met', b):
            b = re.sub(r'(?m)^\s*= note: this error originates in the macro `verus`.*\n?', '', b)
            b = re.sub(r'(?m)^.*\u2714\n?', '', b)  # the parts that hold
            m = re.search(r'--> (crates/[^:\s]+)', b)
            yield b.rstrip(), m.group(1) if m else ''


def one(crate, want, env, plain, left):
    """0 verified, 1 a proof failed, 2 it does not compile, 3 the plain check failed first."""
    files = {crate: load(crate)}
    ext = deps(crate, files, env)
    src = files[crate]
    # `hide(X)` crashes Verus when nothing else the targets reach names X; then it does nothing, so it is dropped (and remembered)
    memo = os.path.join(HOME, 'idle-%s' % hashlib.sha256(json.dumps(sorted((p, sorted(n or ())) for p, n in want.items())).encode()).hexdigest()[:12])
    idle = read(memo).split() if os.path.exists(memo) else []
    for slice in (True, False):
        while True:
            code, objs, err = verify(crate, src, want, ext, env, slice, plain, idle)
            m = re.search(r'undeclared variable fuel%[\w!%&.]*?(\w+)\.\W', err) if code else None
            if not m or m.group(1) in idle:
                break
            idle.append(m.group(1))
            put(memo, ' '.join(idle))
        for name in idle:
            print('dev: %s: a target\'s hide(%s) reaches nothing here and was left out; if the whole crate has the same, quick.sh crashes on it ("undeclared variable fuel%%"): remove it' % (crate, name), flush=True)
        if code is None:
            return 3
        diags = list(show(err))
        v = objs[-1]['verification-results'] if objs else {}
        # the slice drops by name; if that broke something outside the targets, keep every item and only cut bodies
        if code == 0 or v.get('errors') or not slice or all(f in want for b, f in diags if f and b.startswith('error')):
            break
        print('dev: %s: the slice did not compile, trying again with every item kept' % crate, flush=True)
    rows = fns(objs)
    slow = {r['function'].split('::', 1)[1] for r in rows if r['rlimit'] > CAP}
    unsure = 0
    if slow and all(r['rlimit'] > CAP for r in rows if not r['success']):
        # the slice changes the order of Z3's declarations, which some proofs are sensitive to: ask again without the others
        again = {}
        for p in want:
            n = {x.name for x in chosen(src, want, p) if x.kind == 'fn' and any(s == x.name or s.endswith('::' + x.name) for s in slow)} if src[p][2] else ()
            if n:
                again[p] = n
        code2, objs2, _ = verify(crate, src, again, ext, env, True, plain, idle)
        if code2 is None:
            return 3
        good = {r['function'] for r in fns(objs2) if r['success'] and r['rlimit'] <= CAP}
        for r in rows:
            if r['rlimit'] > CAP and r['function'] in good:
                unsure += 1
                if r['success']:
                    continue
                r['success'] = True
                v['errors'] -= 1
                v['verified'] += 1
                code = 0 if not v['errors'] else code
                diags = [d for d in diags if 'Resource limit' not in d[0] or 'fn %s' % r['function'].split('::')[-1] not in d[0]]
    for b, _ in diags[:16]:
        print(b + '\n')
    if len(diags) > 16:
        print('dev: %d more messages in %s/out/err\n' % (len(diags) - 16, HOME))
    rows.sort(key=lambda r: -r['rlimit'])
    over = [r for r in rows if r['success'] and r['rlimit'] > CAP]
    for i, r in enumerate(rows):
        if i < 1 or i < 4 and r['rlimit'] > CAP // 20 or not r['success'] or r['rlimit'] > CAP:
            print('dev: %5.1f%% of %d  %s%s' % (100 * r['rlimit'] / CAP, CAP, r['function'], '' if r['success'] else '  FAILED'))
    holes = sum(len(re.findall(HOLE, src[p][1][x.a:x.b])) for p in want if src[p][2] for x in chosen(src, want, p))
    axioms = [p for p in sorted(src) if re.search(GLOBAL, src[p][1])]
    # a target Verus made no query for (cfg'd out, or not in this build) was not checked
    named = {r['function'].split('::')[-1] for r in rows}
    none = [x.name for p in want if src[p][2] and want[p] is not None for x in chosen(src, want, p)
            if x.kind == 'fn' and x.body is not None and x.name not in named]
    ok = code == 0 and bool(objs)
    res = '%d verified, %d failed' % (v['verified'], v['errors']) if ok or v.get('errors') else 'it does not compile'
    if not ok:
        none = []
    why = ['%d assume, admit or external in the targets' % holes] * bool(holes) + ['a `global` size axiom in %s' % ' '.join(axioms)] * bool(axioms) \
        + ['no query for %s' % ' '.join(none[:6])] * bool(none) \
        + ['%d over 8M here and under it alone (order-sensitive): run quick.sh' % unsure] * bool(unsure) \
        + ['%d over 8M' % (len(over) - unsure)] * (len(over) > unsure) \
        + ['the users of %s are too many, only the nearest are checked: run quick.sh %s' % (' '.join(left[:6]), crate)] * bool(left)
    word = 'FAILED' if not ok else 'NOT PROVED' if why else 'ok'
    print('dev: %s %s: %s%s (%.1f s)' % (crate, word, res, ''.join('; ' + w for w in why), time.time() - T0), flush=True)
    return 0 if word == 'ok' else 1 if ok or v.get('errors') else 2


def fns(objs):
    return [r for o in objs for m in o['times-ms'].get('smt', {}).get('smt-run-module-times', []) for r in m['function-breakdown']]


def main(args):
    if any(a.startswith('-') for a in args):
        die('usage: dev.sh [CRATE/MOD[/FN] | FILE.rs]..', 2)
    want, said, trait = changed()
    diff = set(want)
    if args:
        want = targets(args)
    if not want:
        print('dev: no item differs from HEAD (name a CRATE/MOD[/FN])')
        return 0
    if HOME.startswith(ROOT + '/') or subprocess.run(['git', '-C', os.path.dirname(BASE), 'rev-parse'], capture_output=True).returncode == 0:
        die('%s is inside a git repo: a cut copy must not be' % BASE, 2)
    os.makedirs(HOME, exist_ok=True)
    lock = open(os.path.join(HOME, 'lock'), 'w')
    fcntl.flock(lock, fcntl.LOCK_EX)
    put(os.path.join(HOME, 'root'), ROOT)
    left = said if args else users(want, said, trait)
    crates = sorted({p.split('/')[1] for p in want})
    env = dict(os.environ, PATH=verus_home() + ':' + os.environ['PATH'], RUSTC_BOOTSTRAP='1')
    env.setdefault('VERUS_Z3_PATH', os.path.join(verus_home(), 'z3'))
    tc = '/usr/lib64/libtcmalloc_minimal.so.4'
    if os.path.exists(tc):
        env['LD_PRELOAD'] = tc
    for p, n in sorted(want.items()):
        print('dev: %s%s: %s' % (p, '' if args or p in diff else ' (users)', 'whole module' if n is None else ' '.join(sorted(n)) or 'items removed'))
    # the shipped compile, on the real tree: a ghost-only import verifies and still fails it, and a caller elsewhere may break
    with open(os.path.join(HOME, 'plain.log'), 'w+') as log:
        plain = subprocess.Popen(['cargo', 'check', '-q', '--locked'] + (['--workspace'] if said else [x for c in crates for x in ('-p', c)]), cwd=ROOT, stdout=log, stderr=log,
                                 env=dict(os.environ, CARGO_TARGET_DIR=os.path.join(HOME, 'plain')), start_new_session=True)
        try:
            got = []
            for c in crates:
                if not any(p.split('/')[1] == c and n != set() for p, n in want.items()) or '[package.metadata.verus]' not in read(os.path.join(ROOT, 'crates', c, 'Cargo.toml')):
                    continue  # nothing Verus reads: cargo check judges it
                got.append(one(c, {p: n for p, n in want.items() if p.split('/')[1] == c and n != set()}, env, plain, [] if args else left))
                if got[-1] >= 2:
                    break
            if 2 in got:  # said above, and rustc would say it again
                stop(plain)
            bad = 2 not in got and plain.wait()
        except BaseException:
            stop(plain)
            raise
        if bad:
            log.seek(0)
            t = log.read()
            errs = [b for b in t.split('\n\n') if b.startswith('error')]
            errs.sort(key=lambda b: not any(p in b for p in want))
            print('\n\n'.join(errs[:6]) + '\n' if errs else t)
            print('dev: cargo check FAILED: %d errors (%.1f s)' % (len(errs), time.time() - T0))
    print('dev: assumed: every fn outside the targets meets its contract')
    if left and args:
        print('dev: NOT RECHECKED: the users of changed %s%s' % (', '.join(left[:12]), ' ..' if len(left) > 12 else ''))
    if said:
        print('dev: NOT RECHECKED: proofs in crates that depend on %s' % ' '.join(crates))
    return 1 if any(got) or bad else 0


def selftest():
    """In a throwaway copy of the tree: the diff picks a wrong assert's fn and names its line; a type error stops the run."""
    d = os.path.realpath(tempfile.mkdtemp(prefix='devfast-selftest-'))
    home = os.path.join(BASE, hashlib.sha256(d.encode()).hexdigest()[:12])
    try:
        for x in ('crates', 'tools', 'scripts', '.cargo', 'Cargo.toml', 'Cargo.lock', 'rust-toolchain.toml'):
            s = os.path.join(ROOT, x)
            (shutil.copytree if os.path.isdir(s) else shutil.copy)(s, os.path.join(d, x), **({'ignore': shutil.ignore_patterns('target')} if os.path.isdir(s) else {}))
        g = ['git', '-C', d, '-c', 'user.name=t', '-c', 'user.email=t@localhost', '-c', 'commit.gpgsign=false', '-c', 'core.hooksPath=/dev/null']
        for c in (['init', '-q'], ['add', '-f', '.'], ['commit', '-q', '-m', 't']):
            subprocess.run(g + c, check=True, capture_output=True)
        f = os.path.join(d, 'crates/wire/src/varint.rs')
        src = read(f)
        ps = scan(src)
        fn = next(x for x in dev_strip.walk(ps[2][0]) if x.kind == 'fn' and x.body is not None)
        line = src.count('\n', 0, fn.body) + 1

        def go(add, *want):
            with open(f, 'w') as h:
                h.write(src[:fn.body + 1] + add + src[fn.body + 1:])
            r = subprocess.run([os.path.join(d, 'scripts/dev.sh')], capture_output=True, text=True)
            o = r.stdout + r.stderr
            miss = [w for w in want if w not in o]
            if miss or (r.returncode == 0) != (add == ' '):
                die('selftest: exit %d, no %r in:\n%s' % (r.returncode, miss, o))
        go(' ', 'no item differs', 'not a check')
        go(' assert(1 == 2);', 'crates/wire/src/varint.rs:%d:' % line, 'assertion failed', 'wire FAILED', 'not a check')
        go(' let x: u8 = true;', 'crates/wire/src/varint.rs:%d:' % line, 'mismatched types', 'not a check')
        # the cut copy is unusable without dev.py's flag
        r = subprocess.run(['cargo', 'check', '--offline'], cwd=home + '/ws/crates/byteq', env=dict(os.environ, CARGO_TARGET_DIR=home + '/x'), capture_output=True, text=True)
        if r.returncode == 0 or 'its proofs are cut out' not in r.stderr:
            die('selftest: a cut copy compiled without --cfg devfast:\n' + r.stderr)
        print('dev: selftest ok')
    finally:
        shutil.rmtree(d, ignore_errors=True)
        shutil.rmtree(home, ignore_errors=True)


if __name__ == '__main__':
    if sys.argv[1:] == ['--selftest']:
        selftest()
    else:
        try:
            sys.exit(main(sys.argv[1:]))
        finally:
            print('dev: not a check (%.1f s)' % (time.time() - T0))
