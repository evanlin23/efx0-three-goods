"""Lemma S (one good protects q and a leader; k4/one4.md §26): checks its hypotheses and its corollary on every uncovered
q-first run (KCASE lines of k4/one4_qfirst.py).  The corollary's hypotheses, at the state P:
  (S1) q holds its top a_q, and B_r ∩ R_q = ∅ (r the last agent of Phase 1 that is not upgraded, k4/c4.md (A1));
  (S2) the agents exposed w.r.t. W = J ∪ B_r (not upgraded, ≠ r, threatened by W with their base) are q and one
       3-good agent x that holds its top a_x, with b_x, c_x ∈ J;
  (S3) some g ∈ {b_x, c_x} lies in every O ⊆ R_q ∩ J with v_q(O) > v_q(a_q), i.e. v_q((R_q ∩ J) ∖ {g}) <= v_q(a_q);
  (S4) S - cap(r) >= 1.
Conclusion (Lemma S + Theorem 1′₄): owner r with C = {g} (g into any slot of an agent other than r) is EFX₀.  The script
CHECKS the conclusion with k3algo.raw_efx0 wherever the hypotheses hold, and tallies them against Theorem B₄ʷ-end (b′)
and the class (F2) of §25.
    python3 k4/one4_shared.py CERTS.json.gz"""
import os, sys, json, gzip, itertools, collections
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, 'c4tools')); sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'k3'))
import k3algo as K
import one4_other_rot as OR, one4_b4w_end as B
from one4_b4w_end import threatened
from one4_qfirst import runs


def lemma_s(l):
    sets, vals, order, blocks, I, v, Y, upg, base, J, w = OR.state(l)
    n, m = I.n, I.m
    q = next(i for i in range(n) if len(sets[i]) == 4)
    nd = [OR.needs(I, v, i, base[i], i in upg) for i in range(n)]
    NA = set().union(*nd)
    fz = {i for i in range(n) if len(base[i]) == 1 and next(iter(base[i])) in NA}
    cap = {i: (0 if i in fz else max(0, 2 - len(base[i]))) for i in range(n)}
    S = sum(cap.values())
    r = max((i for i in range(n) if i not in upg), key=lambda i: order.index(i))
    aq = I.ord[q][0]
    if Y[q] != aq or set(base[r]) & I.R[q]: return 'S1 fails'
    W = sorted(set(J) | set(base[r]))
    E = [x for x in range(n) if x != r and x not in upg and threatened(I, x, W, sorted(base[x]))]
    others = [x for x in E if x != q]
    if q not in E or len(others) != 1: return 'S2 fails'
    x = others[0]
    if len(sets[x]) != 3 or Y[x] != I.ord[x][0] or not {I.ord[x][1], I.ord[x][2]} <= set(J): return 'S2 fails'
    Rq = sorted(I.R[q] & set(J))
    gs = [g for g in (I.ord[x][1], I.ord[x][2]) if sum(v[q][h] for h in Rq if h != g) <= v[q][aq]]
    if not gs: return 'S3 fails'
    if S - cap[r] < 1: return 'S4 fails'
    g = gs[0]
    X = [None] * m
    for i in range(n):
        for h in base[i]: X[h] = i
    y = next(i for i in range(n) if i != r and cap[i] > 0)
    X[g] = y
    for h in range(m):
        if X[h] is None: X[h] = r
    if not K.raw_efx0(n, m, v, X): return 'PROOF FAILS'
    return 'holds'


def oexists(l):
    sets, vals, order, blocks, I, v, Y, upg, base, J, w = OR.state(l)
    q = next(i for i in range(I.n) if len(sets[i]) == 4); aq = I.ord[q][0]
    Rq = sorted(I.R[q] & set(J))
    return any(sum(v[q][g] for g in O) > v[q][aq] for kk in range(2, len(Rq) + 1) for O in itertools.combinations(Rq, kk))


def job(c):
    out = collections.Counter(); fails = []
    for cls, l in runs(c, ['-Q']):
        b4 = B.count_form(l) == 'count holds'
        ls = lemma_s(l)
        cl = 'B4w-end (b\')' if b4 else ('F2' if oexists(l) else 'F1')
        out[(cl, ls)] += 1
        if ls == 'PROOF FAILS': fails.append(l)
    return out, fails


if __name__ == '__main__':
    from multiprocessing import Pool
    import c4check_run
    c4check_run.build()
    print('$ python3 k4/one4_shared.py', *sys.argv[1:], flush=True)
    cs = [c for c in json.load(gzip.open(sys.argv[1], 'rt'))['cores'] if sum(len(s) == 4 for s in c['sets']) == 1]
    T = collections.Counter(); F = []
    with Pool(4) as pool:
        for o, f in pool.imap_unordered(job, cs): T.update(o); F += f
    print('  uncovered q-first runs:', sum(T.values()))
    print('  (class of k4/one4.md §25, Lemma S corollary): runs')
    for k_, c_ in sorted(T.items()): print('   ', k_, c_)
    print('  proof failures:', len(F))
    for l in F[:5]: print('  FAIL', l[:300])
