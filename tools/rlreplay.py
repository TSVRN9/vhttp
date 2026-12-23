# rlreplay.py --logs DIR --out DIR --done FILE --z3 PATH --seeds N [--jobs J]: the seed gate's shared front end
# (scripts/rlimit-seeds.sh, C11 PROOF-BUDGET FRAGILITY). Two seeds' Verus runs send Z3 the same bytes but for the one line
# `(set-option :smt.random_seed <i>)`, and about half of a quic run's CPU is Verus making those bytes. So Verus runs once,
# under seed 0, with `--log smt --log smt-transcript` into DIR (one file pair per Z3 process), and this tool gives the same
# bytes, with only that line changed, to the same Z3 under seeds 1..N-1. It starts on files that stopped growing while Verus
# still runs; when FILE appears (seed 0's exit status) every file is read again and one that changed is replayed again.
# For each seed under which EVERY check-sat answered unsat it writes OUT/seed-<i>.json: seed 0's verdict, version and rows,
# each row's rlimit recomputed from that seed's own answers. It never writes a failing seed's file, and it never judges:
# rlimit-seeds.sh runs Verus itself for each seed without a file, and rlseeds.py reads all N.
# It writes no file at all (so Verus runs every seed) unless all of this holds for seed 0's own run:
#   - it exited 0 with one clean whole-crate results object, and every transcript has its .smt2 (and the other way round);
#   - the .smt2 (which names the fns) is the transcript's queries, line by line, but for comments, blank lines and
#     what follows the last check;
#   - the text has exactly one seed line, and its checks have the shape stats, stats, version, check-sat, stats;
#   - the recorded answers are all unsat, as many as Verus's `verified`, and give, summed per (module, fn), exactly the rows
#     and rlimits Verus printed (fns of one name dealt to their rows in the only way that fits), so a change in how Verus counts or logs turns the replay off instead of misreporting;
#   - replaying every 20th file (and the first) under seed 0 gives the recorded answers (the same Z3, run the same way).
# Exits 0 when it wrote every seed's file, 3 when it left some to Verus (the reason is printed), other values on a crash.
import argparse, collections, concurrent.futures, glob, hashlib, itertools, json, os, re, subprocess, sys, time

SEED = b'(set-option :smt.random_seed 0)'
STATS, VERSION, CHECK = '(get-info :all-statistics)', '(get-info :version)', '(check-sat)'
SHAPE = [STATS, STATS, VERSION, CHECK, STATS]
ANSWER = re.compile(r'\((?::[a-z][a-z0-9_-]*\s+[0-9.]+\s*)+\)|\(:version "[^"]*"\)|unsat')
SPACE = re.compile(r'\s*')
COUNT = re.compile(r':rlimit-count\s+(\d+)')

# below Verus's priority, and the first the kernel kills if memory runs out
FIRST = 'echo 1000 > /proc/self/oom_score_adj; exec nice "$0" -smt2 -in'


class Refuse(Exception):
    pass


def answers(text, what):
    """Z3's answers, as [int rlimit-count | '(:version ..)' | 'unsat']; anything else in the text refuses."""
    out, i = [], 0
    while True:
        i = SPACE.match(text, i).end()
        if i == len(text):
            return out
        m = ANSWER.match(text, i)
        if not m:
            raise Refuse('%s: Z3 answered %r' % (what, text[i:i + 60].split('\n')[0]))
        i, a = m.end(), m[0]
        if a.startswith('(:') and not a.startswith('(:version'):
            c = COUNT.search(a)
            if not c:
                raise Refuse('%s: statistics without an rlimit-count' % what)
            a = int(c[1])
        out.append(a)


def split(raw, what):
    """a transcript's (query bytes, answer text)"""
    q, r, i = [], [], 0
    end = b'\n;;;<<<\n'
    while True:
        while raw[i:i + 1] == b'\n':
            i += 1
        if i == len(raw):
            break
        out, head = (q, b';;;>>> QUERY\n') if len(q) == len(r) else (r, b';;;>>> RESPONSE\n')
        j = raw.find(end, i)
        if not raw.startswith(head, i) or j < 0:
            raise Refuse('%s: not alternating queries and answers' % what)
        out.append(raw[i + len(head):j])
        i = j + len(end)
    if len(q) != len(r) or not q:
        raise Refuse('%s: a query without an answer' % what)
    return b'\n'.join(q) + b'\n', b'\n'.join(r).decode()


def names(smt2, query, what):
    """[(module, fn, span)] of the checks in order, from the two comment lines before each check's (push)"""
    ls = [l.strip() for l in smt2.split('\n')]
    # Verus calls the crate's root module 'root module' here and '' in its results
    mods = [m[1] or '' for m in (re.fullmatch(r";; MODULE '(?:root module|(?:module )?([^ ',]+))(?:, function .*)?'", l) for l in ls) if m]
    if len(mods) != 1:
        raise Refuse('%s: %d MODULE lines, not one' % (what, len(mods)))
    # a bit-vector query, a fn's or a `decreases_by`'s, has a Z3 process to itself: one header, one check and no (push)
    head = (';; Function-Def ', ';; Spec-Termination ')
    bare = '(push)' not in ls and ls.count(CHECK) == 1 and sum(l.startswith(head) for l in ls) == 1
    out, key = [], None
    for i, l in enumerate(ls):
        if l == '(push)' or bare and i > 1 and ls[i - 2].startswith(head):
            m = re.fullmatch(r';; (?:Function-Def|Spec-Termination) (\S+)', ls[i - 2]) if i > 1 else None
            if key or not m or not re.fullmatch(r';; \S.*:\d+:\d+: \d+:\d+ \(#\d+\)', ls[i - 1]):
                raise Refuse('%s: line %d: a (push) with no fn and span before it' % (what, i + 1))
            key = (mods[0], m[1], ls[i - 1])
        elif l == '(pop)':
            key = None
        elif l == CHECK:
            if not key:
                raise Refuse('%s: line %d: a check that names no fn' % (what, i + 1))
            out.append(key)
    code = [l for l in ls if l and l[0] != ';']
    # declarations and a (pop) after the last check are logged but not sent
    sent = [s for s in (l.strip() for l in query.decode().split('\n')) if s]
    if code[:len(sent)] != sent or CHECK in code[len(sent):]:
        raise Refuse('%s: the .smt2 is not the text Z3 was sent' % what)
    return out


def deltas(ans, what):
    """each check's rlimit, from its five answers"""
    if len(ans) % 5:
        raise Refuse('%s: %d answers, not five per check' % (what, len(ans)))
    out = []
    for i in range(0, len(ans), 5):
        a, b, v, u, e = ans[i:i + 5]
        if not (isinstance(a, int) and isinstance(b, int) and str(v).startswith('(:version') and u == 'unsat'
                and isinstance(e, int) and a <= b <= e):
            raise Refuse('%s: check %d has the answers %r' % (what, i // 5, ans[i:i + 5]))
        out.append(e - b)
    return out


def replay(z3, path, seed, what):
    """(digest of the transcript read, each check's rlimit under SEED or the reason (a str) there is none)"""
    raw = open(path, 'rb').read()
    return hashlib.sha256(raw).digest(), run(z3, raw, seed, what)


def run(z3, raw, seed, what):
    try:
        query, _ = split(raw, what)
        ls = query.split(b'\n')
        if query.count(b'random_seed') != 1 or ls.count(SEED) != 1:
            raise Refuse('%s: not exactly one seed line' % what)
        ls[ls.index(SEED)] = SEED.replace(b' 0)', b' %d)' % seed)
        query = b'\n'.join(ls)
        p = subprocess.run(['sh', '-c', FIRST, z3], input=query, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if p.returncode != 0:
            raise Refuse('%s: Z3 exited %d' % (what, p.returncode))
        return deltas(answers(p.stdout.decode(), what), what)
    except Refuse as e:
        return str(e)


def results(path):
    t, dec, i, objs = open(path).read(), json.JSONDecoder(), 0, []
    while True:
        i = t.find('{', i)
        if i < 0:
            break
        try:
            o, i = dec.raw_decode(t, i)
        except ValueError:
            i += 1
            continue
        if 'verification-results' in o:
            objs.append(o)
    if len(objs) != 1:
        raise Refuse('seed 0: %d results objects, not one' % len(objs))
    return objs[0]


def rows(obj):
    """{(module, fn): [rlimit per row]}: two fns may print one name (impls of two types' views)"""
    out = collections.defaultdict(list)
    for m in obj['times-ms']['smt']['smt-run-module-times']:
        for f in m['function-breakdown']:
            if f['success'] is not True:
                raise Refuse('seed 0: row %s is not a success' % f['function'])
            out[m['module'], f['function']].append(f['rlimit'])
    return out


def total(per_file, named):
    """{(module, fn): {span: rlimit}}"""
    out = collections.defaultdict(collections.Counter)
    for b, ds in per_file.items():
        if len(ds) != len(named[b]):
            raise Refuse('%s: %d checks, %d names' % (b, len(ds), len(named[b])))
        for (m, f, span), d in zip(named[b], ds):
            out[m, f][span] += d
    return out


def assign(want, got):
    """{(module, fn): {span: row}}: the one way to deal seed 0's checks to Verus's rows that gives every row's rlimit"""
    if set(want) != set(got):
        raise Refuse("seed 0: %s is not in both the logs and Verus's rows" % (min(set(want) ^ set(got)),))
    out = {}
    for k, r in want.items():
        g = sorted(got[k].items())
        if len(r) == 1:
            ways = {(0,) * len(g)} if sum(got[k].values()) == r[0] else set()
        elif len(r) ** len(g) > 100000:
            raise Refuse('seed 0: %s: %d rows for %d spans' % (k, len(r), len(g)))
        else:
            ways = {w for w in itertools.product(range(len(r)), repeat=len(g))
                    if [sum(d for (_, d), x in zip(g, w) if x == i) for i in range(len(r))] == r}
            if len(ways) > 1:  # rows of one value: swapping them is not a different answer
                ways = {min(ways)} if len({frozenset(frozenset(i for i, x in enumerate(w) if x == y) for y in set(w))
                                           for w in ways}) == 1 else ways
        if len(ways) != 1:
            raise Refuse("seed 0: %d ways to give the logs' %s to Verus's rows %s for %s" % (len(ways), g[:4], r, k))
        out[k] = dict(zip((s for s, _ in g), min(ways)))
    return out


def main():
    ap = argparse.ArgumentParser()
    for o in ('--logs', '--out', '--done', '--z3'):
        ap.add_argument(o, required=True)
    ap.add_argument('--seeds', type=int, required=True)
    ap.add_argument('--jobs', type=int, default=len(os.sched_getaffinity(0)))
    a = ap.parse_args()
    seeds = range(1, a.seeds)
    early = concurrent.futures.ThreadPoolExecutor(max(1, a.jobs // 2))
    ex = concurrent.futures.ThreadPoolExecutor(a.jobs)
    sent = {}  # (file, seed) -> future
    size, ppid = {}, os.getppid()

    def path(b):
        return '%s/%s.smt_transcript' % (a.logs, b)

    def send(b, s, to=ex):
        sent[b, s] = to.submit(replay, a.z3, path(b), s, 'seed %d: %s' % (s, b))

    try:
        # while Verus runs: a file that has not grown for 8 polls is probably finished (the end re-reads it either way)
        while not os.path.exists(a.done):
            if os.getppid() != ppid:
                sys.exit('rlreplay: rlimit-seeds.sh is gone')
            for p in glob.glob(glob.escape(a.logs) + '/*.smt_transcript'):
                b, n = os.path.basename(p)[:-len('.smt_transcript')], os.path.getsize(p)
                if size.get(b, (None, 0))[0] != n:
                    size[b] = (n, 0)
                elif (b, 1) not in sent and n:
                    size[b] = (n, size[b][1] + 1)
                    if size[b][1] >= 8:
                        for s in seeds:
                            send(b, s, early)
            time.sleep(0.5)
        early.shutdown(wait=False, cancel_futures=True)
        if open(a.done).read().strip() != '0':
            raise Refuse('seed 0: Verus failed')
        obj = results(a.out + '/seed-0.json')
        v = obj['verification-results']
        if not (v['success'] is True and v['errors'] == 0 and v['encountered-error'] is False
                and v['encountered-vir-error'] is False and v['is-verifying-entire-crate'] is True):
            raise Refuse('seed 0: run not clean')
        want = rows(obj)
        ls = {e: {f[:-len(e)] for f in os.listdir(a.logs) if f.endswith(e)} for e in ('.smt2', '.smt_transcript')}
        if ls['.smt2'] != ls['.smt_transcript'] or not ls['.smt2']:
            raise Refuse('seed 0: %d .smt2 files, %d transcripts, not the same names' % tuple(len(x) for x in ls.values()))
        files = sorted(ls['.smt2'])
        named, base, digest, canary = {}, {}, {}, {}
        for b in files:
            raw, smt2 = (open('%s/%s.%s' % (a.logs, b, e), 'rb').read() for e in ('smt_transcript', 'smt2'))
            if not raw and CHECK.encode() not in smt2:
                continue  # a module with nothing to check: Verus logs its declarations and sends nothing
            query, ans = split(raw, b)
            named[b] = names(smt2.decode(), query, b)
            base[b] = deltas(answers(ans, 'seed 0: ' + b), 'seed 0: ' + b)
            digest[b] = hashlib.sha256(raw).digest()
            if len(named) % 20 == 1:
                canary[b] = ex.submit(replay, a.z3, path(b), 0, 'seed 0: ' + b)
        if sum(map(len, base.values())) != v['verified']:
            raise Refuse('seed 0: %d checks logged, Verus counts %r verified' % (sum(map(len, base.values())), v['verified']))
        row = assign(want, total(base, named))
        for b, f in canary.items():
            if f.result() != (digest[b], base[b]):
                raise Refuse('seed 0: replaying %s does not give its recorded answers' % b)
        # a file replayed early and grown since is replayed again; the biggest first, so none is left running alone
        for b in sorted(named, key=lambda b: -os.path.getsize(path(b))):
            for s in seeds:
                f = sent.get((b, s))
                if f is None or f.cancelled() or f.done() and f.result()[0] != digest[b]:
                    send(b, s)
        ds, bad = {}, set()
        todo = {sent[b, s]: (b, s) for b in named for s in seeds}
        while todo:
            for f in concurrent.futures.wait(todo, return_when=concurrent.futures.FIRST_COMPLETED).done:
                b, s = todo.pop(f)
                h, d = f.result()
                if h != digest[b]:  # it was running at the check above
                    send(b, s)
                    todo[sent[b, s]] = b, s
                elif isinstance(d, str):  # printed as it comes, so a failing fn shows before the run ends
                    bad.add(s)
                    print('rlreplay: %s' % d, flush=True)
                else:
                    ds[b, s] = d
        for s in seeds:
            if s in bad:
                continue
            t = total({b: ds[b, s] for b in named}, named)
            mods = collections.defaultdict(list)
            for (m, fn), r in want.items():
                for i in range(len(r)):
                    n = sum(d for span, d in t[m, fn].items() if row[m, fn][span] == i)
                    mods[m].append({'function': fn, 'rlimit': n, 'success': True})
            o = {'replayed-from': 'seed-0.json', 'verification-results': v, 'verus': obj['verus'], 'times-ms': {'smt': {
                'smt-run-module-times': [{'module': m, 'function-breakdown': r} for m, r in mods.items()]}}}
            tmp = '%s/replay.tmp' % a.out
            with open(tmp, 'w') as g:
                json.dump(o, g)
            os.replace(tmp, '%s/seed-%d.json' % (a.out, s))
        if bad:
            raise Refuse('seed(s) %s left to Verus' % ' '.join(map(str, sorted(bad))))
    except (Refuse, KeyError, TypeError, OSError, UnicodeDecodeError) as e:
        print('rlreplay: %s%s' % ('' if isinstance(e, Refuse) else 'unreadable run: %r: ' % type(e).__name__, e), flush=True)
        ex.shutdown(wait=True, cancel_futures=True)
        sys.exit(3)
    ex.shutdown()


if __name__ == "__main__":
    main()
