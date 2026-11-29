"""q-first runs (k4/one4.md §17): every insertion sequence whose first insertion is the 4-good agent q (k4/c4check.c -Q),
with the theorems of k4/c4.md and A₄⁺(o) for every owner (-P2), LB's P-step key.  Tallies the uncovered runs
(KCASE lines) by class, and checks that q is processed first in each.
    python3 k4/one4_qfirst.py CERTS.json.gz"""
import sys, json, gzip, subprocess, collections
sys.path.insert(0, 'k4/c4tools'); sys.path.insert(0, 'k4'); sys.path.insert(0, 'k3')
import c4omega1 as O, lb4_run, c4check_run
def runs(c, extra):
    seen = set(); out = []
    for K in (1, 2, 3, 4, 5):
        p = subprocess.run([O.BIN, '-X', '-Y', '-P2', '-u2', '-i20', '-o0', '-r1', '-w0', '-c0', '-f3', '-Z3', '-K%d' % K, '-KL100000'] + extra,
                           input=lb4_run.encode(c['sets'], c['m'], False), capture_output=True, text=True)
        for l in p.stderr.split('\n'):
            if not l.startswith('KCASE'): continue
            key = (K, l.split(' upg=')[0])
            if key in seen: continue
            seen.add(key); out.append((O.CLS[K], l))
    return out
def job(c):
    out = collections.Counter()
    for cls, l in runs(c, ['-Q']):
        sets, vals, order, *_ = O.parse(l)
        q = next(i for i in range(len(sets)) if len(sets[i]) == 4)
        out[(cls, 'q first' if order[0] == q else 'q NOT first')] += 1
    return out
if __name__ == '__main__':
    c4check_run.build()
    print('$ python3 k4/one4_qfirst.py', *sys.argv[1:], flush=True)
    from multiprocessing import Pool
    cs = [c for c in json.load(gzip.open(sys.argv[1], 'rt'))['cores'] if sum(len(s) == 4 for s in c['sets']) == 1]
    Tl = collections.Counter()
    with Pool(4) as p:
        for o in p.imap_unordered(job, cs): Tl.update(o)
    for k, v in sorted(Tl.items()): print(v, k)
    print('uncovered q-first runs:', sum(Tl.values()))
