"""Monotonicity of the entry move (k4/one4.md §16; EVIDENCE).  For every uncovered run (one 4-good agent; KCASE lines as in
k4/one4_coverage.py) and every entry t (a terminal that needs a good, §14), apply the entry move of §15 (t inserted at
its block's start, then P-steps first in ρ's order, then envy-free upgrades) and record omega' - omega, for the
last-processed entry and for the best entry.
    python3 k4/one4_entry_mono.py CERTS.json.gz"""
import sys, json, gzip, collections
sys.path.insert(0, 'k4/c4tools'); sys.path.insert(0, 'k4'); sys.path.insert(0, 'k3')
import c4omega1 as O, c4trace as T, one4_coverage as CV, one4_firstins as F
from one4_entry_move import rerun
def job(c):
    out = collections.Counter()
    for cls, l in CV.runs(c):
        if l == 'CAP': continue
        sets, vals, order, blocks, picks, upg, Jpost, w = O.parse(l)
        I = T.Inst(sets, vals); n = I.n; Y = [None if y < 0 else y for y in picks]
        q = next(i for i in range(n) if len(sets[i]) == 4)
        above = lambda i: set(I.ord[i][:I.rank[i][Y[i]]]) if Y[i] is not None else set(I.R[i])
        NA = set().union(*[above(i) for i in range(n) if i not in upg])
        Fz = {i for i in range(n) if i not in upg and Y[i] is not None and Y[i] in NA}
        ents = sorted([t for t in range(n) if t not in upg and t not in Fz and above(t)], key=order.index)
        res = []
        for t in ents:
            prefix = [a for a in order if blocks[a] < blocks[t]]
            leaders0 = {a for a in prefix if a == next(b for b in order if blocks[b] == blocks[a])}
            Y2, seq, lead = rerun(I, prefix + [t], [a for a in order if a not in prefix and a != t])
            st = F.state(I, Y2, seq, leaders0 | lead | {t})
            res.append(st.omega() - w)
        last = res[-1]; best = min(res)
        out[('last entry d_omega %+d' % last, 'best entry d_omega %+d' % best)] += 1
    return out
if __name__ == '__main__':
    import c4check_run; c4check_run.build()
    print('$ python3 k4/one4_entry_mono.py', *sys.argv[1:], flush=True)
    from multiprocessing import Pool
    cs = [c for c in json.load(gzip.open(sys.argv[1], 'rt'))['cores'] if sum(len(s) == 4 for s in c['sets']) == 1]
    Tl = collections.Counter()
    with Pool(3) as p:
        for o in p.imap_unordered(job, cs): Tl.update(o)
    for k, c in sorted(Tl.items()): print(c, k)
