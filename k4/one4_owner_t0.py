"""Lemma T (owner t₀; k4/one4.md §32).  For every uncovered q-first run (KCASE lines of k4/one4_qfirst.py), with r, W_r,
T_0, β as in §29, check the hypotheses of Lemma T:
  (T-a) r is 3-good, holds its top a_r, and b_r, c_r ∈ J;
  (T-b) T_0 = {t_0} has a terminal t_0 with B_{t_0} ∩ R_q = ∅, and some g ∈ {b_r, c_r} has v_q((R_q ∩ J) ∖ {g}) <= v_q(a_q);
  (T-c) every agent x ∉ U, x ≠ t_0, threatened by J ∪ B_{t_0} with its base is q, r, or exposed w.r.t. W_r;
  (T-d) β = 0;
and q holds a_q.  Conclusion: owner t_0 is valid; the script CHECKS it through Theorem A₄ˢ(t_0) (k4/one4_a4s.py, whose
certified completion is confirmed by raw_efx0), and tallies the hypotheses on the 444 runs of §30's open case
(#Q = 2, ω >= 2, (s2) failing with r's pair equal to Q).
    python3 k4/one4_owner_t0.py CERTS.json.gz"""
import os, sys, json, gzip, itertools, collections
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, 'c4tools')); sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'k3'))
import one4_other_rot as OR, one4_a4s as A, one4_deficit as DF, one4_shared as SH
from one4_b4w_end import threatened
from one4_qfirst import runs


def lemma_t(l):
    sets, vals, order, blocks, I, v, Y, upg, base, J, w = OR.state(l)
    n = I.n
    q = next(i for i in range(n) if len(sets[i]) == 4)
    nd = [OR.needs(I, v, i, base[i], i in upg) for i in range(n)]
    NA = set().union(*nd)
    fz = {i for i in range(n) if len(base[i]) == 1 and next(iter(base[i])) in NA}
    Tm = [i for i in range(n) if i not in upg and i not in fz]
    r = max((i for i in range(n) if i not in upg), key=lambda i: order.index(i))
    aq = I.ord[q][0]
    Q = set(I.R[q]) & set(J)
    if Y[q] != aq: return 'q does not hold a_q', None
    if not (len(sets[r]) == 3 and Y[r] == I.ord[r][0] and set(I.ord[r][1:3]) <= set(J)): return 'T-a fails', None
    T0 = [t for t in Tm if blocks[t] == blocks[q] and t != r]
    if len(T0) != 1 or set(base[T0[0]]) & I.R[q]: return 'T-b fails', None
    t0 = T0[0]
    if not any(sum(v[q][h] for h in Q if h != g) <= v[q][aq] for g in I.ord[r][1:3]): return 'T-b fails', None
    Wr = sorted(set(J) | set(base[r])); Wt = sorted(set(J) | set(base[t0]))
    for x in range(n):
        if x in upg or x in (t0, q, r): continue
        if threatened(I, x, Wt, sorted(base[x])) and not threatened(I, x, Wr, sorted(base[x])): return 'T-c fails', None
    if DF.deficit(l)[2] != 0: return 'T-d fails', None
    return 'holds', t0


def in_444(l):
    sets, vals, order, blocks, I, v, Y, upg, base, J, w = OR.state(l)
    if w < 2 or not SH.oexists(l): return False
    q = next(i for i in range(I.n) if len(sets[i]) == 4)
    Q = set(I.R[q]) & set(J)
    r = max((i for i in range(I.n) if i not in upg), key=lambda i: order.index(i))
    return len(Q) == 2 and len(sets[r]) == 3 and Y[r] == I.ord[r][0] and set(I.ord[r][1:3]) == Q


def job(c):
    out = collections.Counter(); bad = []
    for cls, l in runs(c, ['-Q']):
        v_, t0 = lemma_t(l)
        k = in_444(l)
        out[('444 class' if k else 'other', v_)] += 1
        if v_ == 'holds':
            rr, res = A.analyse(l)
            dp, ds, ok, ne, nf = res[t0]
            if ds > 0 or ok is False: bad.append(l)
    return out, bad


if __name__ == '__main__':
    from multiprocessing import Pool
    import c4check_run
    c4check_run.build()
    print('$ python3 k4/one4_owner_t0.py', *sys.argv[1:], flush=True)
    cs = [c for c in json.load(gzip.open(sys.argv[1], 'rt'))['cores'] if sum(len(s) == 4 for s in c['sets']) == 1]
    T = collections.Counter(); Bd = []
    with Pool(int(os.environ.get('WORKERS', '2'))) as pool:
        for o, b in pool.imap_unordered(job, cs): T.update(o); Bd += b
    print('  uncovered q-first runs:', sum(T.values()))
    print('  (class, Lemma T hypotheses): runs')
    for k_, c_ in sorted(T.items()): print('   ', k_, c_)
    print('  hypotheses hold but owner t0 not certified by A4s(t0) (violations):', len(Bd))
    for l in Bd[:5]: print('  VIOLATION', l[:300])
