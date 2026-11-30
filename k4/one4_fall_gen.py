"""Lemma F′ (the fall when q's junk alone does not beat a_q, with Lemma D's count; k4/one4.md §36).  For each
uncovered q-first run (KCASE lines; --n6: the n = 6 sample of §33), with r, W_r, T_0, k*, β, π_x as in §29, check:
  (H-a) q holds a_q, T_0 ≠ ∅, and v_q(R_q ∩ J) <= v_q(a_q);
  (H-b) r holds a pick Y_r; a frozen k ≠ q whose pick r needs has O = R_k ∩ W_r with Y_r ∉ O; the fall P′ (r takes Y_k,
        k holds O) is valid and k is free in P′; no agent other than r that is free in P is frozen in P′;
  (H-c) every exposed (w.r.t. W_r) 3-good agent x other than q has π_x ⊄ O, and every free exposed agent other than r, k
        has at most one good of R_x in O;
  (H-d) if β = 1, some agent other than k that is frozen in P is free in P′.
Conclusion: owner k of P′ is valid.  CHECKED with Theorem Φ's exact owner test for that fall (k4/one4_fall.falls,
raw_efx0).  Tallied against Lemma F (§27) and B₄ʷ-end (b′) on the runs with (H-a).
    python3 k4/one4_fall_gen.py CERTS.json.gz
    python3 k4/one4_fall_gen.py --n6"""
import os, sys, json, gzip, itertools, collections, re
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, 'c4tools')); sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'k3'))
import one4_other_rot as OR, one4_deficit as DF, one4_fall as FA, one4_fall_f1 as FF, one4_b4w_end as B
from one4_b4w_end import threatened
from one4_qfirst import runs


def val(v, i, S): return sum(v[i].get(g, 0) for g in S)


def lemma_fprime(l):
    sets, vals, order, blocks, I, v, Y, upg, base, J, w = OR.state(l)
    n, m = I.n, I.m
    q = next(i for i in range(n) if len(sets[i]) == 4)
    aq = I.ord[q][0]
    rq, t0, beta, ds, bound = DF.deficit(l)
    if Y[q] != aq or t0 < 1 or val(v, q, I.R[q] & set(J)) > v[q][aq]: return 'H-a fails', None
    nd = [OR.needs(I, v, i, base[i], i in upg) for i in range(n)]
    NA = set().union(*nd)
    fz = {i for i in range(n) if len(base[i]) == 1 and next(iter(base[i])) in NA}
    r = max((i for i in range(n) if i not in upg), key=lambda i: order.index(i))
    if Y[r] is None: return 'H-b fails', None
    Wr = set(J) | {Y[r]}; Wr_s = sorted(Wr)
    E = [x for x in range(n) if x not in (q, r) and x not in upg and threatened(I, x, Wr_s, sorted(base[x]))]
    verdict = 'H-b fails'
    for k in sorted(fz - {q}):
        if Y[k] not in nd[r]: continue
        Ok = frozenset(I.R[k] & Wr)
        if Y[r] in Ok: continue
        b2 = list(base); b2[r] = frozenset([Y[k]]); b2[k] = Ok
        nd2 = [nd[i] if i in upg else ({x for x in I.R[k] if x not in Ok and (not Ok or v[k][x] > val(v, k, Ok))} if i == k
               else OR.needs(I, v, i, b2[i], False)) for i in range(n)]
        NA2 = set().union(*nd2)
        J2 = set(range(m)) - set().union(*b2)
        if J2 & NA2 or any(len(b2[i]) >= 2 and b2[i] & NA2 for i in range(n)): continue
        fz2 = {i for i in range(n) if len(b2[i]) == 1 and next(iter(b2[i])) in NA2}
        if k in fz2: continue
        if any(i not in fz and i not in upg and i != r and i in fz2 for i in range(n)): continue
        verdict = 'H-c fails'
        if any(len(sets[x]) == 3 and set(I.ord[x][1:3]) & set(J) <= Ok for x in E if x != k): continue
        if any(x not in fz and x != k and len(I.R[x] & Ok) > 1 for x in E): continue
        verdict = 'H-d fails'
        if beta == 1 and not any(i != k and i in fz and i not in fz2 for i in range(n)): continue
        return 'holds', k
    return verdict, None


def classify(l):
    v_, k = lemma_fprime(l)
    ok = None
    if v_ == 'holds':
        st, fs = FA.falls(l)
        ok = any(x[0] == k and isinstance(x[2], set) and 'k' in x[2] and x[3] for x in fs)
    other = ('Lemma F' if FF.lemma_f(l) == 'holds' else '-', 'B4w-end' if B.count_form(l) == 'count holds' else '-')
    return v_, ok, other


def job(c):
    out = collections.Counter(); bad = []
    for cls, l in runs(c, ['-Q']):
        v_, ok, other = classify(l)
        if v_ == 'H-a fails': continue
        out[(v_,) + other] += 1
        if v_ == 'holds' and not ok: bad.append(l)
    return out, bad


if __name__ == '__main__':
    import c4check_run
    c4check_run.build()
    print('$ python3 k4/one4_fall_gen.py', *sys.argv[1:], flush=True)
    T = collections.Counter(); Bd = []
    if sys.argv[1] == '--n6':
        d = json.load(gzip.open(os.path.join(HERE, '..', 'results', 'k4_one4_n6_sample_inputs.json.gz'), 'rt'))
        U = {}
        for c in d['cores']:
            for h in c.get('hits', []):
                for l in h['kcase']: U.setdefault(re.sub(r' upg=.*', '', l), l)
        for l in U.values():
            v_, ok, other = classify(l)
            if v_ == 'H-a fails': continue
            T[(v_,) + other] += 1
            if v_ == 'holds' and not ok: Bd.append(l)
    else:
        from multiprocessing import Pool
        cs = [c for c in json.load(gzip.open(sys.argv[1], 'rt'))['cores'] if sum(len(s) == 4 for s in c['sets']) == 1]
        with Pool(int(os.environ.get('WORKERS', '3'))) as pool:
            for o, b in pool.imap_unordered(job, cs): T.update(o); Bd += b
    print('  runs with (H-a) (no set of q\'s junk beats a_q), by (Lemma F′ verdict, Lemma F, B4w-end (b′)):')
    for k_, c_ in sorted(T.items()): print('   ', k_, c_)
    print('  violations (hypotheses hold, owner k not valid):', len(Bd))
    for l in Bd[:5]: print('  VIOLATION', l[:300])
