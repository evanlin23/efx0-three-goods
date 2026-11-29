"""Smallest n = 5 uncovered runs in which every entry move raises omega (attempts/k4-entry-move-monotone.md).
    python3 attempts/k4_entry_move_monotone_fail.py"""
import sys, json, gzip
sys.path.insert(0, 'k4/c4tools'); sys.path.insert(0, 'k4'); sys.path.insert(0, 'k3')
import c4omega1 as O, c4trace as T, one4_coverage as CV, one4_firstins as F
from one4_entry_move import rerun
def fails(l):
    sets, vals, order, blocks, picks, upg, Jpost, w = O.parse(l)
    I = T.Inst(sets, vals); n = I.n; Y = [None if y < 0 else y for y in picks]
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
        res.append((st.omega() - w, t, Y2))
    return min(r[0] for r in res) > 0, res
def job(c):
    for cls, l in CV.runs(c):
        if l == 'CAP': continue
        f, res = fails(l)
        if f: return (c['m'], cls, l, res)
    return None
if __name__ == '__main__':
    import c4check_run; c4check_run.build()
    from multiprocessing import Pool
    cs = sorted([c for c in json.load(gzip.open('results/k4_certs_5_n4_1.json.gz', 'rt'))['cores'] if sum(len(s) == 4 for s in c['sets']) == 1], key=lambda c: c['m'])
    found = []
    with Pool(4) as p:
        for o in p.imap(job, cs, chunksize=2):
            if o: found.append(o)
            if len(found) >= 3: break
    for m, cls, l, res in sorted(found, key=lambda t: (t[0], len(t[2])))[:2]:
        print(m, cls); print(l); print('  entries (d_omega, t, new picks):', res)
