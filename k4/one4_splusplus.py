"""Corollary S⁺⁺ (k4/one4.md §35): when q has three junk goods and every set of them worth more than a_q contains the
pair {b_x, c_x} of some 3-good agent x ≠ q holding its top (that is, (s2) of §20 fails for every valid O), owner r is
valid.  For every uncovered q-first run (KCASE lines; with --n6 the n = 6 sample of §33), compute Q = R_q ∩ J, the
valid O ⊆ Q, and 𝒫 = the pairs {b_x, c_x} ⊆ Q of 3-good agents x ≠ q holding their tops; where #Q = 3, some O is valid
and every valid O contains a pair of 𝒫, CHECK that owner r is certified by Theorem A₄ˢ(r) (k4/one4_a4s.py; its
completion is confirmed by raw_efx0).  Also tallies #𝒫, and checks the remark of §35 that #T₀ >= 2 gives (s1′).
    python3 k4/one4_splusplus.py CERTS.json.gz
    python3 k4/one4_splusplus.py --n6"""
import os, sys, json, gzip, itertools, collections, re
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, 'c4tools')); sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'k3'))
import one4_other_rot as OR, one4_a4s as A
from one4_qfirst import runs


def check(l):
    sets, vals, order, blocks, I, v, Y, upg, base, J, w = OR.state(l)
    n = I.n
    q = next(i for i in range(n) if len(sets[i]) == 4)
    aq = I.ord[q][0]
    Q = set(I.R[q]) & set(J)
    if len(Q) != 3 or Y[q] != aq: return None
    vQ = lambda S: sum(v[q][g] for g in S)
    valid = [set(O) for kk in (2, 3) for O in itertools.combinations(sorted(Q), kk) if vQ(O) > v[q][aq]]
    if not valid: return None
    pairs = {frozenset(I.ord[x][1:3]) for x in range(n) if x != q and x not in upg and len(sets[x]) == 3
             and Y[x] == I.ord[x][0] and set(I.ord[x][1:3]) <= Q}
    if not all(any(P <= O for P in pairs) for O in valid): return None
    r, res = A.analyse(l)
    dp, ds, ok, ne, nf = res[r]
    return len(pairs), (ds <= 0 and ok is not False)


def job(c):
    out = collections.Counter(); bad = []
    for cls, l in runs(c, ['-Q']):
        x = check(l)
        if x is None: continue
        out[('#pairs %d' % x[0], 'owner r certified' if x[1] else 'NOT CERTIFIED')] += 1
        if not x[1]: bad.append(l)
    return out, bad


if __name__ == '__main__':
    import c4check_run
    c4check_run.build()
    print('$ python3 k4/one4_splusplus.py', *sys.argv[1:], flush=True)
    T = collections.Counter(); Bd = []
    if sys.argv[1] == '--n6':
        d = json.load(gzip.open(os.path.join(HERE, '..', 'results', 'k4_one4_n6_sample_inputs.json.gz'), 'rt'))
        U = {}
        for c in d['cores']:
            for h in c.get('hits', []):
                for l in h['kcase']: U.setdefault(re.sub(r' upg=.*', '', l), l)
        import one4_deficit as DF, one4_b4w_end_s123 as S
        S1 = collections.Counter()
        for l in U.values():
            x = check(l)
            if x is not None:
                T[('#pairs %d' % x[0], 'owner r certified' if x[1] else 'NOT CERTIFIED')] += 1
                if not x[1]: Bd.append(l)
            if DF.deficit(l)[1] >= 2: S1[S.analyse(l).split(' s3')[0]] += 1
        print('  n = 6 sample: distinct uncovered q-first runs', len(U))
        print('  runs with #T0 >= 2, by (s1 first alternative, s2):', dict(S1))
    else:
        from multiprocessing import Pool
        cs = [c for c in json.load(gzip.open(sys.argv[1], 'rt'))['cores'] if sum(len(s) == 4 for s in c['sets']) == 1]
        with Pool(int(os.environ.get('WORKERS', '3'))) as pool:
            for o, b in pool.imap_unordered(job, cs): T.update(o); Bd += b
    print('  runs with #Q = 3, a valid O, and a pair of 𝒫 inside every valid O: by (#𝒫, owner r):', dict(T))
    print('  violations:', len(Bd))
    for l in Bd[:5]: print('  VIOLATION', l[:300])
