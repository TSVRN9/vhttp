#!/usr/bin/env python3
# Upper bound on CT-ASM certificate keys per root (docs/design/ct-asm.md §17.7): call strings over direct calls and tail
# jmps of the shipped executable, terminal calls cut. Measurement only; it gates nothing.
# Usage: ct-asm-callstrings.py <executable> <asm/roots.txt> <asm/report-os.txt>
import re, subprocess, sys
X, roots_f, rep_f = sys.argv[1:4]
out = subprocess.run(["objdump","-d","--no-show-raw-insn","-C",X], capture_output=True, text=True).stdout
fns = {}; cur=None; addr_of={}
hdr = re.compile(r'^([0-9a-f]+) <(.+)>:$'); ins = re.compile(r'^\s+([0-9a-f]+):\s+(\S+)\s*(.*)$')
for l in out.splitlines():
    m = hdr.match(l)
    if m: cur = m.group(2); fns[cur] = {"n":0,"calls":[]}; addr_of[cur]=int(m.group(1),16); continue
    m = ins.match(l)
    if m and cur:
        f = fns[cur]; f["n"] += 1; op, rest = m.group(2), m.group(3)
        t = re.search(r'<([^>+]+)(\+0x[0-9a-f]+)?>', rest)
        if t and (op.startswith("call") or (op.startswith("jmp") and t.group(1) != cur and not t.group(2))):
            f["calls"].append(t.group(1))
term = re.compile(r'panicking|slice_index_fail|unwrap_failed|handle_error|handle_alloc_error|panic_')
status = {}
for l in open(rep_f):
    p = l.split()
    if p[0]=="asm-root": status[p[1]] = p[2]
    elif p[0]=="reject": status[p[1]] = "pending"
print("| root | status | fns | insns (one state per pc) | call strings | Σ insns over (cs, fn) | ratio |")
print("|---|---|---|---|---|---|---|")
tot=[0,0]
for r in [l.strip() for l in open(roots_f)]:
    if status.get(r) == "absent" or r not in fns: continue
    sys.setrecursionlimit(10000)
    cnt = {}
    def walk(f, stk):
        cnt[f] = cnt.get(f,0)+1
        if cnt[f] > 10**6: raise SystemExit("blowup "+r)
        for c in fns.get(f,{"calls":[]})["calls"]:
            if term.search(c) or c not in fns or c in stk: continue
            walk(c, stk|{c})
    walk(r, {r})
    a = sum(fns[f]["n"] for f in cnt); b = sum(fns[f]["n"]*k for f,k in cnt.items()); cs = sum(cnt.values())
    tot[0]+=a; tot[1]+=b
    print(f"| {r} | {status.get(r)} | {len(cnt)} | {a} | {cs} | {b} | {b/a:.1f} |")
print(f"| total | | | {tot[0]} | | {tot[1]} | {tot[1]/tot[0]:.1f} |")
