"""Lemma F (the fall when q needs Y_r; k4/one4.md §27): checks its hypotheses on every uncovered q-first run (KCASE lines
of k4/one4_qfirst.py).  At the state P, with r the last agent of Phase 1 that is not upgraded (k4/c4.md (A1)):
  (F-a) q holds its top a_q, and v_q(R_q ∩ J) <= v_q(a_q);
  (F-b) no agent other than q, r, k and the upgraded agents is threatened by J with its base;
  (F-c) r holds a pick Y_r; k ≠ q is frozen, holds Y_k, and r needs Y_k; R_k ∩ (J ∪ {Y_r}) = {g} with g ∈ J; and the
        third good h of k is in no base of two goods, or v_k(h) < v_k(g);
  (F-d) S' - cap'(k) >= 1 after the fall (r takes Y_k, k holds {g}; = S - cap(r) + |F_r| - ε by the accounting lemma of
        §24).
Conclusion: owner k with bundle J (Y_r into the slot of a free agent other than k) is EFX₀.  The script CHECKS the
conclusion with k3algo.raw_efx0, the accounting identity of §24 (F_r and ε computed from their definitions), and tallies
the result against the classes of §25.
    python3 k4/one4_fall_f1.py CERTS.json.gz"""
import os, sys, json, gzip, itertools, collections
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, 'c4tools')); sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'k3'))
import k3algo as K
import one4_other_rot as OR, one4_b4w_end as B, one4_shared as SH
from one4_b4w_end import threatened
from one4_qfirst import runs


def val(v, i, S): return sum(v[i].get(g, 0) for g in S)


def lemma_f(l):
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
    if Y[q] != aq or val(v, q, I.R[q] & set(J)) > v[q][aq]: return 'F-a fails'
    if Y[r] is None: return 'F-c fails'
    Wr = set(J) | {Y[r]}
    verdict = 'F-c fails'
    for k in sorted(fz - {q}):
        if Y[k] not in nd[r]: continue
        Ok = I.R[k] & Wr
        if len(Ok) != 1: continue
        g = next(iter(Ok))
        if g not in J: continue
        h = next(x for x in I.R[k] if x not in (Y[k], g))
        if v[k][h] > v[k][g] and any(len(base[i]) >= 2 and h in base[i] for i in range(n)): continue
        if any(threatened(I, j, sorted(J), sorted(base[j])) for j in range(n) if j not in (q, r, k) and j not in upg):
            verdict = 'F-b fails'; continue
        b2 = list(base); b2[r] = frozenset([Y[k]]); b2[k] = frozenset([g])
        nd2 = [nd[i] if i in upg else ({x for x in I.R[k] if x != g and v[k][x] > v[k][g]} if i == k else OR.needs(I, v, i, b2[i], False))
               for i in range(n)]
        NA2 = set().union(*nd2)
        fz2 = {i for i in range(n) if len(b2[i]) == 1 and next(iter(b2[i])) in NA2}
        cap2 = {i: (0 if i in fz2 else max(0, 2 - len(b2[i]))) for i in range(n)}
        room = sum(cap2.values()) - cap2[k]
        # the accounting identity of §24
        Fr = [i for i in range(n) if i != k and i in fz and Y[i] is not None and Y[i] in I.R[r] and I.rank[r][Y[i]] > I.rank[r][Y[k]]
              and I.rank[r][Y[i]] < I.rank[r][Y[r]] and not any(Y[i] in nd[j] for j in range(n) if j != r)
              and Y[i] not in nd2[k]]
        eps = 1 if (v[k][h] > v[k][g] and any(Y[i] == h for i in range(n) if i not in fz and i not in upg)) else 0
        if room != S - cap[r] + len(Fr) - eps: return 'ACCOUNTING FAILS'
        if room < 1: verdict = 'F-d fails'; continue
        X = [None] * m
        for i in range(n):
            for x in b2[i]: X[x] = i
        y = next(i for i in range(n) if i != k and cap2[i] > 0)
        X[Y[r]] = y
        for x in range(m):
            if X[x] is None: X[x] = k
        if sorted(x for x in range(m) if X[x] == k) != sorted(J): return 'PROOF FAILS (bundle)'
        if not K.raw_efx0(n, m, v, X): return 'PROOF FAILS'
        return 'holds'
    return verdict


def job(c):
    out = collections.Counter(); fails = []
    for cls, l in runs(c, ['-Q']):
        b4 = B.count_form(l) == 'count holds'
        cl = 'B4w-end (b\')' if b4 else ('F2' if SH.oexists(l) else 'F1')
        lf = lemma_f(l)
        out[(cl, lf)] += 1
        if 'FAILS' in lf and lf not in ('F-a fails', 'F-b fails', 'F-c fails', 'F-d fails'): fails.append((lf, l))
    return out, fails


if __name__ == '__main__':
    from multiprocessing import Pool
    import c4check_run
    c4check_run.build()
    print('$ python3 k4/one4_fall_f1.py', *sys.argv[1:], flush=True)
    cs = [c for c in json.load(gzip.open(sys.argv[1], 'rt'))['cores'] if sum(len(s) == 4 for s in c['sets']) == 1]
    T = collections.Counter(); F = []
    with Pool(4) as pool:
        for o, f in pool.imap_unordered(job, cs): T.update(o); F += f
    print('  uncovered q-first runs:', sum(T.values()))
    print('  (class of k4/one4.md §25, Lemma F): runs')
    for k_, c_ in sorted(T.items()): print('   ', k_, c_)
    print('  proof or accounting failures:', len(F))
    for v_, l in F[:5]: print('  ', v_, l[:300])
