#!/usr/bin/env python3
"""The two leak checks of scripts/ct-leak.sh over the shipped build of crates/crypto.

  ct_leak.py ir ALLOW SRCDIR LL..      no branch in the LLVM IR consumes a value derived from crypto::bignum::ct_mask (cat-C14)
  ct_leak.py memcheck ALLOW SRCDIR XML  every report of the memory check (tools/ct-memcheck) is at an allowed line (mem-binary-ct)

For `ir`:

Read the optimised IR of one crate and follow each result of a ct_mask call forward: through instructions, through
memory, and into and out of the module's own functions. A finding is a tainted
  - br/switch condition or indirectbr target (the row),
  - select condition (the backend may turn a select into a jump),
  - load, store or atomic address (a secret index),
  - divisor or dividend (variable-time division),
  - callee (indirect call).
The analysis is flow-insensitive and context-insensitive, and errs toward taint. An opcode or a line it does not know
is an error, so a new IR form cannot pass unread.

Not a proof, and no TRUSTED row rests on it: it reads IR, not the object code, and a leak that LLVM made from the 0/1
bit before there was a mask has no ct_mask call to start from (the memory check reads the object code for that)."""
import collections
import os
import re
import sys
import xml.etree.ElementTree as ElementTree

MASK = re.compile(r'6crypto6bignum7ct_mask$')

# Opcodes whose result is a function of their value operands alone.
PURE = {
    'add', 'sub', 'mul', 'and', 'or', 'xor', 'shl', 'lshr', 'ashr', 'trunc', 'zext', 'sext', 'icmp', 'phi', 'select',
    'getelementptr', 'bitcast', 'ptrtoint', 'inttoptr', 'extractvalue', 'insertvalue', 'extractelement', 'insertelement',
    'shufflevector', 'freeze', 'udiv', 'sdiv', 'urem', 'srem',
}
VOID = {'br', 'switch', 'ret', 'unreachable', 'resume', 'fence', 'indirectbr'}
OTHER = {'load', 'store', 'call', 'invoke', 'alloca', 'landingpad', 'atomicrmw', 'cmpxchg'}
# byteq::wipe: writes zeros over what it is given, so neither its argument nor the buffer becomes secret by it.
WIPE = re.compile(r'5byteq4wipe')
# Pointers these make are new objects; a value they are given is not stored in them.
ALLOC = re.compile(r'__rust_alloc|__rdl_alloc|__rust_realloc')

NAME = r'(?:"(?:[^"\\]|\\.)*"|[-A-Za-z$._0-9]+)'
LOCAL = re.compile(r'%' + NAME)
GLOBAL = re.compile(r'@' + NAME)
LABEL = re.compile(r'label %' + NAME)


class Fail(Exception):
    pass


def split_top(s):
    """Split at commas outside brackets and quotes."""
    out, depth, cur, q = [], 0, '', False
    for c in s:
        if c == '"':
            q = not q
        if not q:
            if c in '([{<':
                depth += 1
            elif c in ')]}>':
                depth -= 1
            elif c == ',' and depth == 0:
                out.append(cur.strip())
                cur = ''
                continue
        cur += c
    if cur.strip():
        out.append(cur.strip())
    return out


def paren(s, at):
    """The text inside the parentheses opening at s[at]."""
    depth = 0
    for i in range(at, len(s)):
        if s[i] == '(':
            depth += 1
        elif s[i] == ')':
            depth -= 1
            if depth == 0:
                return s[at + 1:i]
    raise Fail('unbalanced parentheses: %s' % s)


class Ins:
    def __init__(self, line, no, dbg=None):
        self.dbg = dbg
        self.no = no
        self.text = line
        m = re.match(r'(%' + NAME + r') = (.*)$', line)
        self.res, body = (m.group(1), m.group(2)) if m else (None, line)
        body = re.sub(r'^(tail|musttail|notail) ', '', body)
        self.op = body.split(' ', 1)[0]
        self.body = body
        if self.op not in PURE | VOID | OTHER:
            raise Fail('line %d: unknown instruction: %s' % (no, line))


class Fn:
    def __init__(self, name, params):
        self.name = name
        self.params = params
        self.ins = []
        self.val = set()        # tainted SSA values
        self.roots = collections.defaultdict(set)   # SSA pointer -> objects it may point into


def parse(path):
    fns, meta = {}, {}
    cur, pend = None, ''
    with open(path, encoding='utf-8') as f:
        for no, raw in enumerate(f, 1):
            line = re.sub(r'\s*;.*$', '', raw.rstrip('\n')) if not raw.lstrip().startswith(';') else ''
            line = line.strip()
            if not line:
                continue
            if cur is None:
                m = re.match(r'!([0-9]+) = (?:distinct )?!(DI[A-Za-z]+)\((.*)\)$', line)
                if m:
                    meta[m.group(1)] = (m.group(2), dict(re.findall(r'(\w+): ("(?:[^"\\]|\\.)*"|![0-9]+|[0-9]+)', m.group(3))))
                if line.startswith('define '):
                    g = GLOBAL.search(line)
                    name = g.group(0)[1:].strip('"')
                    args = split_top(paren(line, g.end()))
                    params = []
                    for a in args:
                        m = LOCAL.findall(a)
                        if not m:
                            raise Fail('%s:%d: unnamed parameter' % (path, no))
                        params.append(m[-1])
                    cur = Fn(name, params)
                continue
            if line == '}':
                fns[cur.name] = cur
                cur = None
                continue
            if re.match(NAME + r':', line):
                continue
            # switch tables and invoke/landingpad continuations span lines
            if pend:
                line = pend + ' ' + line
                pend = ''
            if (line.startswith('switch ') and not line.endswith(']')) or re.match(r'(%\S+ = )?invoke ', line) and ' unwind ' not in line:
                pend = line
                continue
            if line.startswith(('cleanup', 'catch ', 'filter ', '#dbg')):
                continue
            dbg = re.search(r'!dbg !([0-9]+)', line)
            line = re.sub(r'(,? ![A-Za-z_.0-9]+ ![0-9]+)+$', '', line)
            cur.ins.append(Ins(line, no, dbg.group(1) if dbg else None))
    for fn in fns.values():
        fn.meta = meta
    return fns


class Module:
    def __init__(self, paths):
        self.fns = {}
        for p in paths:
            for name, f in parse(p).items():
                # internal fns of two units may share a name only if they are the same symbol
                if name in self.fns:
                    raise Fail('%s is defined twice' % name)
                self.fns[name] = f
        self.obj = set()     # tainted objects
        self.ptr_in = collections.defaultdict(set)    # object -> objects that pointers stored in it may point into
        self.param_val = collections.defaultdict(set)   # fn -> indices of tainted params
        self.param_roots = collections.defaultdict(set)  # (fn, i) -> objects
        self.ret_val = set()
        self.ret_roots = collections.defaultdict(set)
        self.changed = True

    def add(self, s, items):
        n = len(s)
        s.update(items)
        if len(s) != n:
            self.changed = True

    def roots(self, fn, tok):
        if tok.startswith('@'):
            return {'G:' + tok}
        return fn.roots.get(tok, set())

    def operands(self, text):
        text = LABEL.sub('label L', text)
        return LOCAL.findall(text) + GLOBAL.findall(text)

    def tainted(self, fn, toks):
        return any(t in fn.val for t in toks)

    def reach(self, objs):
        """objs and everything pointers in them lead to."""
        seen, todo = set(), list(objs)
        while todo:
            o = todo.pop()
            if o in seen:
                continue
            seen.add(o)
            todo.extend(self.ptr_in.get(o, ()))
        return seen

    def taint_res(self, fn, ins):
        if ins.res is None:
            raise Fail('line %d: a tainted value with no result: %s' % (ins.no, ins.text))
        self.add(fn.val, [ins.res])

    def call(self, fn, ins):
        b = ins.body
        m = re.search(r'(@' + NAME + r'|%' + NAME + r')\(', b)
        if not m:
            raise Fail('line %d: no callee: %s' % (ins.no, ins.text))
        callee = m.group(1)
        args = split_top(paren(b, m.end() - 1))
        toks = [self.operands(a) for a in args]
        vals = [t[-1] if t else None for t in toks]
        cname = callee[1:].strip('"')
        if callee.startswith('@') and MASK.search(cname):
            self.taint_res(fn, ins)
        if callee.startswith('@') and WIPE.search(cname):
            return
        if callee.startswith('@llvm.'):
            if cname.startswith(('llvm.memcpy', 'llvm.memmove')):
                dst, src = vals[0], vals[1]
                srco = self.roots(fn, src)
                if any(o in self.obj for o in srco) or src in fn.val:
                    self.add(self.obj, self.roots(fn, dst))
                for o in self.roots(fn, dst):
                    for s in srco:
                        self.add(self.ptr_in[o], self.ptr_in.get(s, ()))
                return
            if cname.startswith('llvm.memset'):
                if vals[1] in fn.val:
                    self.add(self.obj, self.roots(fn, vals[0]))
                return
            if cname.startswith(('llvm.lifetime', 'llvm.assume', 'llvm.experimental.noalias')):
                return
            if ins.res and any(v in fn.val for v in vals if v):
                self.taint_res(fn, ins)
            return
        target = self.fns.get(cname) if callee.startswith('@') else None
        if target is not None:
            if len(target.params) != len(args):
                raise Fail('line %d: arity: %s' % (ins.no, ins.text))
            for i, v in enumerate(vals):
                if v is None:
                    continue
                if v in fn.val:
                    self.add(self.param_val[cname], [i])
                self.add(self.param_roots[(cname, i)], self.roots(fn, v))
            if ins.res:
                if cname in self.ret_val:
                    self.taint_res(fn, ins)
                self.add(fn.roots[ins.res], self.ret_roots[cname])
            return
        # Code outside the module: given secret data, its result and whatever it can write are secret.
        objs = self.reach({o for v in vals if v for o in self.roots(fn, v)})
        hot = any(v in fn.val for v in vals if v) or any(o in self.obj for o in objs)
        if ALLOC.search(cname):
            if ins.res:
                self.add(fn.roots[ins.res], {'H:%s:%d' % (fn.name, ins.no)})
                if 'realloc' in cname:
                    src = self.roots(fn, vals[0])
                    if any(o in self.obj for o in src):
                        self.add(self.obj, fn.roots[ins.res])
            return
        if hot:
            if ins.res:
                self.taint_res(fn, ins)
            for a, v in zip(args, vals):
                if v and ' readonly' not in a:
                    self.add(self.obj, self.roots(fn, v))
        if ins.res and 'ptr' in b[:m.start()]:
            self.add(fn.roots[ins.res], objs | {'H:%s:%d' % (fn.name, ins.no)})

    def step(self, fn, ins):
        op, ops = ins.op, self.operands(ins.body)
        if op in PURE:
            if op in ('getelementptr', 'bitcast', 'inttoptr', 'phi', 'select', 'insertvalue', 'extractvalue',
                      'insertelement', 'extractelement', 'shufflevector', 'freeze'):
                for t in (ops[1:] if op == 'select' and ops else ops):
                    self.add(fn.roots[ins.res], self.roots(fn, t))
            if self.tainted(fn, ops):
                self.taint_res(fn, ins)
        elif op == 'alloca':
            self.add(fn.roots[ins.res], {'A:%s:%s' % (fn.name, ins.res)})
        elif op == 'load':
            addr = ops[-1]
            objs = self.roots(fn, addr)
            if addr in fn.val or any(o in self.obj for o in objs):
                self.taint_res(fn, ins)
            for o in objs:
                self.add(fn.roots[ins.res], self.ptr_in.get(o, ()))
        elif op == 'store':
            parts = split_top(ins.body[len('store '):])
            val, addr = self.operands(parts[0]), self.operands(parts[1])[-1]
            for o in self.roots(fn, addr):
                if self.tainted(fn, val):
                    self.add(self.obj, [o])
                for v in val:
                    self.add(self.ptr_in[o], self.roots(fn, v))
        elif op in ('call', 'invoke'):
            self.call(fn, ins)
        elif op == 'ret':
            for t in ops:
                if t in fn.val:
                    self.add(self.ret_val, [fn.name])
                self.add(self.ret_roots[fn.name], self.roots(fn, t))
        elif op in ('atomicrmw', 'cmpxchg'):
            if self.tainted(fn, ops):
                self.add(self.obj, self.roots(fn, ops[0]))
                self.taint_res(fn, ins)
        elif op == 'landingpad':
            pass

    def run(self):
        while self.changed:
            self.changed = False
            for name, fn in self.fns.items():
                for i in self.param_val.get(name, ()):
                    self.add(fn.val, [fn.params[i]])
                for i, p in enumerate(fn.params):
                    self.add(fn.roots[p], self.param_roots.get((name, i), set()) or {'P:%s:%d' % (name, i)})
                for ins in fn.ins:
                    self.step(fn, ins)

    def findings(self):
        out = []
        for name, fn in sorted(self.fns.items()):
            for ins in fn.ins:
                op, b = ins.op, ins.body
                kind = None
                if op == 'br':
                    m = re.match(r'br i1 (%' + NAME + ')', b)
                    if m and m.group(1) in fn.val:
                        kind = 'br'
                elif op in ('switch', 'indirectbr'):
                    ops = self.operands(b)
                    if ops and ops[0] in fn.val:
                        kind = op
                elif op == 'select':
                    m = re.match(r'select (?:[a-z]+ )*(?:i1|<\d+ x i1>) (%' + NAME + ')', b)
                    if m and m.group(1) in fn.val:
                        kind = 'select'
                elif op == 'load':
                    if self.operands(b)[-1] in fn.val:
                        kind = 'load-address'
                elif op == 'store':
                    if self.operands(split_top(b[len('store '):])[1])[-1] in fn.val:
                        kind = 'store-address'
                elif op in ('udiv', 'sdiv', 'urem', 'srem'):
                    if self.tainted(fn, self.operands(b)):
                        kind = 'division'
                elif op in ('call', 'invoke'):
                    m = re.search(r'(%' + NAME + r')\(', b)
                    if m and m.group(1) in fn.val:
                        kind = 'callee'
                if kind:
                    out.append((name, kind, ins))
        return out

    def frames(self, fn, ins):
        """The source frames of an instruction, innermost first: (file, line). Empty without line tables."""
        out, at = [], ins.dbg
        while at is not None:
            kind, f = fn.meta[at]
            if kind != 'DILocation':
                raise Fail('line %d: !%s is not a location' % (ins.no, at))
            scope = f['scope'][1:]
            while 'file' not in fn.meta[scope][1]:
                scope = fn.meta[scope][1]['scope'][1:]
            file = fn.meta[fn.meta[scope][1]['file'][1:]][1]
            out.append((os.path.join(file['directory'].strip('"'), file['filename'].strip('"')), int(f.get('line', 0))))
            at = f['inlinedAt'][1:] if 'inlinedAt' in f else None
        return out

    def mask_defined(self):
        return any(MASK.search(n) for n in self.fns)

    def mask_sites(self):
        """fn -> the number of ct_mask calls in it."""
        c = collections.Counter()
        for name, fn in self.fns.items():
            for ins in fn.ins:
                if ins.op in ('call', 'invoke'):
                    m = re.search(r'@(' + NAME + r')\(', ins.body)
                    if m and MASK.search(m.group(1).strip('"')):
                        c[name] += 1
        return c


def path_of(mangled):
    """The path of a v0 symbol, without crate hashes or generic arguments: enough to name a fn in the allow file."""
    s = re.sub(r'Cs[0-9A-Za-z]+_', 'C', mangled)
    out, i = [], 0
    while i < len(s):
        m = re.compile(r'[1-9][0-9]*').match(s, i)
        if m:
            n = int(m.group(0))
            i = m.end() + (1 if s[m.end():m.end() + 1] == '_' else 0)
            out.append(s[i:i + n])
            i += n
        else:
            i += 1
    return '::'.join(out)


def source_line(files, path, line):
    if path not in files:
        with open(path, encoding='utf-8') as f:
            files[path] = f.read().split('\n')
    return ' '.join(files[path][line - 1].split())


def site(files, mod, src, fn, ins):
    """`<file>: <text>` of the innermost frame of the instruction that lies in the crate's sources."""
    for file, line in mod.frames(fn, ins):
        if file.startswith(src.rstrip('/') + '/'):
            return '%s: %s' % (file[len(src.rstrip('/')) + 1:], source_line(files, file, line))
    return 'no source line'


def read_allow(path):
    """`mask FN N`: FN has N ct_mask calls. `allow KIND FN FILE: TEXT` under a `# reason` line: a finding that may stay
    (KIND `memcheck` and FN `-` for the memory check's reports, which are keyed by the source line alone)."""
    masks, allow, reason = {}, set(), False
    with open(path, encoding='utf-8') as f:
        for no, line in enumerate(f, 1):
            line = line.rstrip('\n')
            if not line.strip():
                reason = False
            elif line.startswith('#'):
                reason = True
            elif line.startswith('mask '):
                _, fn, n = line.split()
                masks[fn] = int(n)
            elif line.startswith('allow '):
                if not reason:
                    raise Fail('%s:%d: an allow line needs a `#` reason above its block' % (path, no))
                _, kind, fn, at = line.split(' ', 3)
                allow.add((kind, fn, at))
            else:
                raise Fail('%s:%d: unknown line' % (path, no))
    return masks, allow


def memcheck(allow_path, src, xml):
    """Each report's innermost frame in the crate's sources is an allowed line, and each allowed line is reported: a
    line that no longer is would also say that the harness no longer reaches it."""
    _, allow = read_allow(allow_path)
    allow = {a for a in allow if a[0] == 'memcheck'}
    src = src.rstrip('/')
    bad, files, seen, n = [], {}, set(), 0
    for e in ElementTree.parse(xml).getroot().findall('error'):
        kind = e.findtext('kind')
        if kind.startswith('Leak_'):
            continue
        n += 1
        at = None
        for f in e.find('stack').findall('frame'):
            d = f.findtext('dir') or ''
            if d == src or d.startswith(src + '/'):
                full = d + '/' + f.findtext('file')
                at = '%s: %s' % (full[len(src) + 1:], source_line(files, full, int(f.findtext('line'))))
                break
        key = ('memcheck', '-', at)
        if at is not None and kind in ('UninitCondition', 'UninitValue') and key in allow:
            seen.add(key)
        else:
            where = ' <- '.join(f.findtext('fn') or '?' for f in e.find('stack').findall('frame')[:4])
            bad.append('%s at %s (%s)' % (kind, at or 'no line of crypto', where))
    for key in sorted(allow - seen):
        bad.append('stale allow line: %s %s %s' % key)
    return sorted(set(bad)), '%d reports, all at %d allowed lines' % (n, len(seen))


def check(allow_path, src, lls):
    """Returns the problems, one line each, and a summary."""
    mod = Module(lls)
    mod.run()
    masks, allow = read_allow(allow_path)
    bad, files, seen, selects = [], {}, set(), 0
    if not mod.mask_defined():
        bad.append('crypto::bignum::ct_mask is not a fn of the IR (inlined?): there is nothing to follow')
    got = {path_of(n): c for n, c in mod.mask_sites().items()}
    for fn in sorted(set(got) | set(masks)):
        if got.get(fn, 0) != masks.get(fn, 0):
            bad.append('%s calls ct_mask %d times, the allow file says %d' % (fn, got.get(fn, 0), masks.get(fn, 0)))
    for name, kind, ins in mod.findings():
        # not a jump: whether the backend makes one of it is read in the object code (scripts/ct-leak.sh's memory check)
        if kind == 'select':
            selects += 1
            continue
        key = (kind, path_of(name), site(files, mod, src, mod.fns[name], ins))
        seen.add(key)
        if key not in allow:
            bad.append('a mask-derived value reaches a %s: allow %s %s %s' % ((kind,) + key))
    for kind, fn, at in sorted(a for a in allow - seen if a[0] != 'memcheck'):
        bad.append('stale allow line: %s %s %s' % (kind, fn, at))
    return sorted(set(bad)), '%d fns, %d ct_mask calls, %d allowed sites, %d selects on a tainted condition' % (
        len(mod.fns), sum(got.values()), len(seen & allow), selects)


def main(argv):
    if not (len(argv) >= 4 and argv[0] == 'ir' or len(argv) == 4 and argv[0] == 'memcheck'):
        print('usage: ct_leak.py ir ALLOW SRCDIR LL.. | ct_leak.py memcheck ALLOW SRCDIR XML', file=sys.stderr)
        return 2
    try:
        bad, summary = check(argv[1], argv[2], argv[3:]) if argv[0] == 'ir' else memcheck(*argv[1:])
    except Fail as e:
        print('ct-leak: %s' % e, file=sys.stderr)
        return 1
    for b in bad:
        print('ct-leak: %s' % b, file=sys.stderr)
    if bad:
        return 1
    print('ct-leak: %s ok (%s)' % (argv[0], summary))
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.argv[1:]))
