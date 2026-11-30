"""Lemma T′ (owner t₀ when q is not threatened by J ∪ B_{t₀}; k4/one4.md §37).  For every uncovered q-first run (KCASE
lines; --n6: the n = 6 sample), with r, W_r, T_0, β, E_r as in §29, check the hypotheses:
  (T′-a) q holds a_q; some t₀ ∈ T_0 has B_{t₀} ∩ R_q = ∅; v_q(R_q ∩ J) <= v_q(a_q);
  (T′-b) every agent x ∉ U, x ≠ t₀, threatened by W_{t₀} = J ∪ B_{t₀} with its base is r or in E_r;
  (T′-c) if β = 1, r is not threatened by W_{t₀} with its base.
Conclusion: t₀ is a valid owner; CHECKED through Theorem A₄ˢ(t₀) (k4/one4_a4s.py, completion confirmed by raw_efx0).
Tallied against the branch of §36 (no valid O ⊆ J) and its two subclasses.
    python3 k4/one4_owner_t0b.py CERTS.json.gz
    python3 k4/one4_owner_t0b.py --n6"""
import os, sys, json, gzip, itertools, collections, re
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, 'c4tools')); sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'k3'))
import one4_other_rot as OR, one4_a4s as A, one4_deficit as DF
from one4_b4w_end import threatened
from one4_qfirst import runs


def lemma_tprime(l):
    sets, vals, order, blocks, I, v, Y, upg, base, J, w = OR.state(l)
    n = I.n
    q = next(i for i in range(n) if len(sets[i]) == 4)
    aq = I.ord[q][0]
    nd = [OR.needs(I, v, i, base[i], i in upg) for i in range(n)]
    NA = set().union(*nd)
    fz = {i for i in range(n) if len(base[i]) == 1 and next(iter(base[i])) in NA}
    Tm = [i for i in range(n) if i not in upg and i not in fz]
    r = max((i for i in range(n) if i not in upg), key=lambda i: order.index(i))
    Q = set(I.R[q]) & set(J)
    branch = 'no valid O' if sum(v[q][g] for g in Q) <= v[q][aq] else 'valid O'
    if Y[q] != aq or branch == 'valid O': return branch, 'T′-a fails', None
    beta = DF.deficit(l)[2]
    Wr = sorted(set(J) | set(base[r]))
    Er = {x for x in range(n) if x not in (r,) and x not in upg and threatened(I, x, Wr, sorted(base[x]))}
    verdict = 'T′-a fails'
    for t0 in [t for t in Tm if blocks[t] == blocks[q] and t != r]:
        if set(base[t0]) & I.R[q]: continue
        verdict = 'T′-b fails'
        Wt = sorted(set(J) | set(base[t0]))
        if any(x not in upg and x not in (t0, r) and x not in Er and threatened(I, x, Wt, sorted(base[x])) for x in range(n)): continue
        verdict = 'T′-c fails'
        if beta == 1 and threatened(I, r, Wt, sorted(base[r])): continue
        return branch, 'holds', t0
    return branch, verdict, None


def job(c):
    out = collections.Counter(); bad = []
    for cls, l in runs(c, ['-Q']):
        br, v_, t0 = lemma_tprime(l)
        if br != 'no valid O': continue
        if v_ == 'holds':
            rr, res = A.analyse(l); ok = res[t0][1] <= 0 and res[t0][2] is not False
            if not ok: bad.append(l)
        out[v_] += 1
    return out, bad


if __name__ == '__main__':
    import c4check_run
    c4check_run.build()
    print('$ python3 k4/one4_owner_t0b.py', *sys.argv[1:], flush=True)
    T = collections.Counter(); Bd = []
    if sys.argv[1] == '--n6':
        d = json.load(gzip.open(os.path.join(HERE, '..', 'results', 'k4_one4_n6_sample_inputs.json.gz'), 'rt'))
        U = {}
        for c in d['cores']:
            for h in c.get('hits', []):
                for l in h['kcase']: U.setdefault(re.sub(r' upg=.*', '', l), l)
        for l in U.values():
            br, v_, t0 = lemma_tprime(l)
            if br != 'no valid O': continue
            if v_ == 'holds':
                rr, res = A.analyse(l); ok = res[t0][1] <= 0 and res[t0][2] is not False
                if not ok: Bd.append(l)
            T[v_] += 1
    else:
        from multiprocessing import Pool
        cs = [c for c in json.load(gzip.open(sys.argv[1], 'rt'))['cores'] if sum(len(s) == 4 for s in c['sets']) == 1]
        with Pool(int(os.environ.get('WORKERS', '3'))) as pool:
            for o, b in pool.imap_unordered(job, cs): T.update(o); Bd += b
    print('  runs of the branch with no valid O ⊆ J, by Lemma T′ verdict:', dict(T))
    print('  violations (hypotheses hold, owner t0 not certified):', len(Bd))
    for l in Bd[:5]: print('  VIOLATION', l[:300])
