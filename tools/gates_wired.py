"""gates_wired.py ROOT: every gate or checker script (scripts/*.sh, scripts/*.py, tools/*.py) is run by quick.sh or
verify.sh, directly or through scripts they run, or is a line of tools/gates-unwired.txt saying what it is instead
(RCA docs/rca/2026-12-03-gate-unwired.md: the input-cost gate ran in neither and rotted unseen for two weeks).
A script reaches another when its code, comments and docstrings dropped, names that file (`x.sh`, `x.py`, or a
Python `import x`). Fails on an unlisted unreached script, a listed one that is reached or missing, a line without a
reason, and an unreadable input. Run as python3 -I."""
import glob, os, re, sys


def die(m):
    print('gates-wired: ' + m, file=sys.stderr)
    sys.exit(1)


def code(path):
    t = open(path, encoding='utf-8').read()
    if path.endswith('.py'):
        t = re.sub(r'(?s)("""|\'\'\').*?\1', '', t)
    return '\n'.join(l for l in t.split('\n') if not l.lstrip().startswith('#'))


def main(root):
    os.chdir(root)
    files = sorted(glob.glob('scripts/*.sh') + glob.glob('scripts/*.py') + glob.glob('tools/*.py'))
    for e in ('scripts/quick.sh', 'scripts/verify.sh'):
        if e not in files: die('no %s' % e)
    txt = {f: code(f) for f in files}
    def refs(f):
        out = set()
        for g in files:
            b = os.path.basename(g)
            if g != f and (re.search(r'(?<![A-Za-z0-9_.-])%s(?![A-Za-z0-9_])' % re.escape(b), txt[f]) or
                           (g.endswith('.py') and re.search(r'\b(?:import|from)\s+%s\b' % re.escape(b[:-3]), txt[f]))):
                out.add(g)
        return out
    seen, work = set(), ['scripts/quick.sh', 'scripts/verify.sh']
    while work:
        f = work.pop()
        if f in seen: continue
        seen.add(f)
        work += sorted(refs(f) - seen)
    lp = 'tools/gates-unwired.txt'
    try:
        lines = [l for l in open(lp, encoding='utf-8').read().split('\n') if l.strip() and not l.startswith('#')]
    except OSError as e:
        die('cannot read %s: %s' % (lp, e))
    listed, fail = {}, []
    for l in lines:
        f = l.split('\t')
        if len(f) != 2 or not f[1].strip(): fail.append('%s: not `PATH<TAB>what it is, if not a gate`: %r' % (lp, l)); continue
        listed[f[0]] = f[1]
    for f in files:
        if f not in seen and f not in listed:
            fail.append('%s is run by neither quick.sh nor verify.sh (wire it into one, or list it in %s with what it is)' % (f, lp))
    for f in sorted(listed):
        if f not in files: fail.append('%s lists %s, which does not exist' % (lp, f))
        elif f in seen: fail.append('%s lists %s, which quick.sh or verify.sh runs (delete the line)' % (lp, f))
    for m in fail: print('gates-wired: ' + m, file=sys.stderr)
    if fail: sys.exit(1)
    print('gates-wired: ok (%d scripts run by quick.sh or verify.sh, %d listed as not gates)' % (len(seen), len(listed)))


if __name__ == '__main__':
    if len(sys.argv) != 2: die('usage: gates_wired.py ROOT')
    main(sys.argv[1])
