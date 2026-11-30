"""Theorem S⁺ (k4/one4.md §31): one good protects q and any exposed leader, with no condition on the other exposed
agents.  For every uncovered q-first run (KCASE lines of k4/one4_qfirst.py), with r, W = J ∪ B_r, T_0 as in §29:
  hypotheses: q holds a_q; B_r ∩ R_q = ∅; T_0 ≠ ∅; some x ∈ E_r, x ≠ q, 3-good, and g ∈ π_x = {b_x, c_x} ∩ J with
              v_q((R_q ∩ J) ∖ {g}) <= v_q(a_q).
  conclusion: owner r is valid; the script CHECKS it through Theorem A₄ˢ(r) (demˢ(r) <= S - cap(r), k4/one4_a4s.py),
              whose completion it also confirms with raw_efx0.
It also checks the derivation for class F2 (§31): if #Q = 3 (Q = R_q ∩ J), some O ⊆ Q is worth more than a_q, and
some exposed 3-good x holding its top has {b_x, c_x} inside every such O, then the hypotheses hold (with g = b_x); and
that every run of class F2 has this structure.
    python3 k4/one4_shared_plus.py CERTS.json.gz"""
import os, sys, json, gzip, itertools, collections
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, 'c4tools')); sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'k3'))
import one4_other_rot as OR, one4_a4s as A, one4_shared as SH
from one4_b4w_end import threatened
from one4_qfirst import runs


def hyp(l):
    sets, vals, order, blocks, I, v, Y, upg, base, J, w = OR.state(l)
    n = I.n
    q = next(i for i in range(n) if len(sets[i]) == 4)
    nd = [OR.needs(I, v, i, base[i], i in upg) for i in range(n)]
    NA = set().union(*nd)
    fz = {i for i in range(n) if len(base[i]) == 1 and next(iter(base[i])) in NA}
    Tm = [i for i in range(n) if i not in upg and i not in fz]
    r = max((i for i in range(n) if i not in upg), key=lambda i: order.index(i))
    aq = I.ord[q][0]
    W = sorted(set(J) | set(base[r]))
    T0 = [t for t in Tm if blocks[t] == blocks[q] and t != r]
    Q = set(I.R[q]) & set(J)
    vQ = lambda S: sum(v[q][g] for g in S)
    h = Y[q] == aq and not (set(base[r]) & I.R[q]) and len(T0) > 0
    ok = False
    if h:
        for x in range(n):
            if x == q or x in upg or len(sets[x]) != 3 or not threatened(I, x, W, sorted(base[x])): continue
            for g in I.ord[x][1:3]:
                if g in J and vQ(Q - {g}) <= v[q][aq]: ok = True
    # the class F2 derivation
    valid = [set(O) for kk in (2, 3) for O in itertools.combinations(sorted(Q), kk) if vQ(O) > v[q][aq]]
    f2 = (len(Q) == 3 and valid
          and any(x != q and x not in upg and len(sets[x]) == 3 and Y[x] == I.ord[x][0] and set(I.ord[x][1:3]) <= Q
                  and threatened(I, x, W, sorted(base[x])) and all(set(I.ord[x][1:3]) <= O for O in valid) for x in range(n)))
    return ok, f2, r


def job(c):
    out = collections.Counter(); bad = []
    for cls, l in runs(c, ['-Q']):
        ok, f2, r = hyp(l)
        cl = 'F2' if (SH.lemma_s(l) == 'holds' and not __import__('one4_b4w_end').count_form(l) == 'count holds') else 'other'
        if ok:
            rr, res = A.analyse(l)
            dp, ds, okc, ne, nf = res[rr]
            if ds > 0 or okc is False: bad.append(('S+ hypotheses hold, owner r not certified', l))
            out['S+ hypotheses hold, owner r certified by A4s(r)'] += 1
        if f2:
            out['F2 structure (#Q = 3, one exposed leader pair inside every valid O)'] += 1
            if not ok: bad.append(('F2 structure without S+ hypotheses', l))
        if cl == 'F2':
            out['class F2 runs'] += 1
            if not f2: bad.append(('class F2 run without the F2 structure', l))
    return out, bad


if __name__ == '__main__':
    from multiprocessing import Pool
    import c4check_run
    c4check_run.build()
    print('$ python3 k4/one4_shared_plus.py', *sys.argv[1:], flush=True)
    cs = [c for c in json.load(gzip.open(sys.argv[1], 'rt'))['cores'] if sum(len(s) == 4 for s in c['sets']) == 1]
    T = collections.Counter(); Bd = []
    with Pool(4) as pool:
        for o, b in pool.imap_unordered(job, cs): T.update(o); Bd += b
    print('  uncovered q-first runs checked; counts:')
    for k_, c_ in sorted(T.items()): print('   ', k_, c_)
    print('  violations:', len(Bd))
    for why, l in Bd[:5]: print('  VIOLATION', why, l[:280])
