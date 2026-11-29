"""Lemma D (the deficit of owner r in a q-first run; k4/one4.md §29).  For every uncovered q-first run (KCASE lines of
k4/one4_qfirst.py), with r the last agent of Phase 1 that is not upgraded, W = J ∪ B_r, block 0 = q's block, B* = r's
block, k* its leader, T_0 the terminals of block 0 other than r:
  rho(q) = least |D|, D ⊆ R_q ∩ J, with q not threatened by W ∖ D (0 if q is not exposed);
  beta   = 1 if k* ≠ q is exposed and frozen and every need chain from k* ends at r, else 0;
  Lemma D: dem^s(r) - (S - cap(r)) <= max(0, rho(q) - |T_0|) + beta   (dem^s as in Theorem A₄ˢ, k4/one4_a4s.py).
The script CHECKS the inequality on every run (it is a proved lemma; a violation would be a counterexample), and tallies
(rho(q), |T_0|, beta, deficit).
    python3 k4/one4_deficit.py CERTS.json.gz"""
import os, sys, json, gzip, itertools, collections
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, 'c4tools')); sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'k3'))
import one4_other_rot as OR, one4_a4s as A
from one4_b4w_end import threatened
from one4_qfirst import runs
INF = 99


def deficit(l):
    sets, vals, order, blocks, I, v, Y, upg, base, J, w = OR.state(l)
    n = I.n
    q = next(i for i in range(n) if len(sets[i]) == 4)
    nd = [OR.needs(I, v, i, base[i], i in upg) for i in range(n)]
    NA = set().union(*nd)
    fz = {i for i in range(n) if len(base[i]) == 1 and next(iter(base[i])) in NA}
    Tm = [i for i in range(n) if i not in upg and i not in fz]
    r = max((i for i in range(n) if i not in upg), key=lambda i: order.index(i))
    W = sorted(set(J) | set(base[r]))
    lead = {}
    for a in order: lead.setdefault(blocks[a], a)
    T0 = [t for t in Tm if blocks[t] == blocks[q] and t != r]
    ks = lead[blocks[r]]
    ends = set()
    def rec(ch):
        z = ch[-1]
        if len(ch) > 1 and z in Tm: ends.add(z); return
        if len(ch) > 1 and z not in fz: return
        for u in range(n):
            if u in ch or u in upg or Y[z] is None or Y[z] not in nd[u]: continue
            rec(ch + [u])
    exposed = lambda x: threatened(I, x, W, sorted(base[x]))
    beta = 0
    if ks != q and ks in fz and exposed(ks):
        rec([ks])
        if ends <= {r}: beta = 1
    rq = 0
    if exposed(q):
        Rj = sorted(I.R[q] & set(J)); rq = INF
        for c_ in range(len(Rj) + 1):
            if any(not threatened(I, q, sorted(set(W) - set(D)), sorted(base[q])) for D in itertools.combinations(Rj, c_)): rq = c_; break
    dp, ds, ok, ne, nf = A.analyse(l)[1][r]
    bound = max(0, rq - len(T0)) + beta
    return rq, len(T0), beta, ds, bound


def job(c):
    out = collections.Counter(); bad = []
    for cls, l in runs(c, ['-Q']):
        rq, t0, beta, ds, bound = deficit(l)
        out[('rho(q)=%s' % ('inf' if rq == INF else rq), '|T0|=%d' % t0, 'beta=%d' % beta, 'deficit %d' % min(ds, 9), 'bound %d' % min(bound, 9))] += 1
        if ds > bound: bad.append(l)
    return out, bad


if __name__ == '__main__':
    from multiprocessing import Pool
    import c4check_run
    c4check_run.build()
    print('$ python3 k4/one4_deficit.py', *sys.argv[1:], flush=True)
    cs = [c for c in json.load(gzip.open(sys.argv[1], 'rt'))['cores'] if sum(len(s) == 4 for s in c['sets']) == 1]
    T = collections.Counter(); Bd = []
    with Pool(4) as pool:
        for o, b in pool.imap_unordered(job, cs): T.update(o); Bd += b
    print('  uncovered q-first runs:', sum(T.values()))
    print('  (rho(q), |T_0|, beta, deficit of A4s(r), bound of Lemma D): runs')
    for k_, c_ in sorted(T.items()): print('   ', k_, c_)
    print('  violations of Lemma D:', len(Bd))
    for l in Bd[:5]: print('  VIOLATION', l[:300])
