"""The fall of k on every uncovered q-first run (k4/one4.md §25; EVIDENCE).  For each uncovered q-first run (KCASE lines
of k4/one4_qfirst.py) the script checks the hypotheses of Theorem Φ (k4/one4.md §24) for the FALL of k:
  k ≠ q frozen with Y_k needed by a terminal t; t takes Y_k, t's base is released; k holds
  O = R_k ∩ (J ∪ B_t) (all of its goods there; O = ∅ is allowed, then k has no pick and needs R_k); owner o free in P';
  P' valid ((V1), (V2)); (c') some C' ⊆ J' with |C'| <= S' - cap'(o) leaves no agent j ≠ o other than the envy-free
  upgraded agents of P threatened by B'_o ∪ (J' ∖ C') with its base.
and confirms each completion with k3algo.raw_efx0.  Tallies, per run and per profile: B₄ʷ-end (b′) holds (§19), the fall
with owner k holds, the fall with some free owner holds.
    python3 k4/one4_fall.py CERTS.json.gz [SAMPLE]"""
import os, sys, re, json, gzip, itertools, collections, random
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, 'c4tools')); sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'k3'))
import k3algo as K
import one4_other_rot as OR
import one4_b4w_end as B
from one4_b4w_end import threatened
from one4_qfirst import runs


def val(v, i, S): return sum(v[i].get(g, 0) for g in S)


def falls(l):
    """for each fall of k: (k, |O|, set of owners o (as 'k', 'q', 'other') for which Theorem Φ's hypotheses hold).
    Raises if a completion that the hypotheses certify is not EFX₀."""
    sets, vals, order, blocks, I, v, Y, upg, base, J, w = OR.state(l)
    n, m = I.n, I.m
    q = next(i for i in range(n) if len(sets[i]) == 4)
    nd = [OR.needs(I, v, i, base[i], i in upg) for i in range(n)]
    NA = set().union(*nd)
    Fz = {i for i in range(n) if i not in upg and Y[i] is not None and Y[i] in NA}
    Tm = [i for i in range(n) if i not in upg and i not in Fz]
    r = max((i for i in range(n) if i not in upg), key=lambda i: order.index(i))     # r of k4/c4.md (A1)
    out = []
    for k, t in [(k, t) for k in sorted(Fz - {q}) for t in Tm if Y[k] in nd[t]]:
        Wr = set(J) | set(base[t])
        Ok = frozenset(I.R[k] & Wr)
        b2 = list(base); b2[t] = frozenset([Y[k]]); b2[k] = Ok
        nd2 = []
        for i in range(n):
            if i in upg: nd2.append(nd[i])
            elif i == k: nd2.append({x for x in I.R[k] if x not in Ok and (not Ok or v[k][x] > val(v, k, Ok))})
            else: nd2.append(OR.needs(I, v, i, b2[i], False))
        NA2 = set().union(*nd2)
        held = set().union(*b2); J2 = sorted(set(range(m)) - held)
        if set(J2) & NA2 or any(len(b2[i]) >= 2 and b2[i] & NA2 for i in range(n)):
            out.append((k, len(Ok), 'invalid', t == r)); continue
        fz2 = {i for i in range(n) if len(b2[i]) == 1 and next(iter(b2[i])) in NA2}
        cap2 = {i: (0 if i in fz2 else max(0, 2 - len(b2[i]))) for i in range(n)}
        S2 = sum(cap2.values())
        owners = set()
        for o in range(n):
            if o in fz2: continue
            room = S2 - cap2[o]; hit = None
            for c_ in range(min(room, len(J2)), -1, -1):
                for C in itertools.combinations(J2, c_):
                    Xo = sorted(set(b2[o]) | (set(J2) - set(C)))
                    if not any(threatened(I, j, Xo, sorted(b2[j])) for j in range(n) if j != o and j not in upg):
                        hit = C; break
                if hit is not None: break
            if hit is None: continue
            X = [None] * m
            for i in range(n):
                for g in b2[i]: X[g] = i
            left = {i: cap2[i] for i in range(n) if i != o}
            for g in hit:
                x = next(i for i in left if left[i] > 0); X[g] = x; left[x] -= 1
            for g in J2:
                if X[g] is None: X[g] = o
            if not K.raw_efx0(n, m, v, X): raise RuntimeError('PROOF FAILS: ' + l)
            owners.add('k' if o == k else ('q' if o == q else 'other'))
        out.append((k, len(Ok), owners, t == r))
    return 'ok', out


def job(c):
    rows = []
    for cls, l in runs(c, ['-Q']):
        b4 = B.count_form(l) == 'count holds'
        st, fs = falls(l)
        fk = any(isinstance(x[2], set) and 'k' in x[2] for x in fs)
        fkr = any(isinstance(x[2], set) and 'k' in x[2] and x[3] for x in fs)
        fk1 = any(isinstance(x[2], set) and 'k' in x[2] and x[1] == 1 for x in fs)
        fo = any(isinstance(x[2], set) and x[2] for x in fs)
        nof = not fs
        vv = re.search(r'vals=(\S+)', l).group(1)
        rows.append((vv, b4, fk, fk1, fo, nof, st, l, fkr))
    return rows


if __name__ == '__main__':
    from multiprocessing import Pool
    import c4check_run
    c4check_run.build()
    print('$ python3 k4/one4_fall.py', *sys.argv[1:], flush=True)
    cs = [c for c in json.load(gzip.open(sys.argv[1], 'rt'))['cores'] if sum(len(s) == 4 for s in c['sets']) == 1]
    if len(sys.argv) > 2: random.seed(5); cs = random.sample(cs, int(sys.argv[2]))
    rows = []
    with Pool(4) as pool:
        for o in pool.imap_unordered(job, cs): rows += o
    print('  uncovered q-first runs:', len(rows))
    T = collections.Counter()
    for vv, b4, fk, fk1, fo, nof, st, l, fkr in rows:
        T[('B4w-end (b\')' if b4 else '-', 'fall, owner k' if fk else ('fall, other owner' if fo else ('no fall' if nof else 'fall fails')))] += 1
    print('  per run (B4w-end, fall):')
    for k_, c_ in sorted(T.items()): print('   ', k_, c_)
    print('  runs where the fall with owner k holds with |O| = 1:', sum(r[3] for r in rows), ', with t = r of k4/c4.md:', sum(r[8] for r in rows))
    print('  runs covered by B4w-end or the fall with owner k:', sum(r[1] or r[2] for r in rows), 'or some fall:', sum(r[1] or r[4] for r in rows))
    print('  runs with no pair (k ≠ q frozen, terminal t needing Y_k):', sum(r[5] for r in rows), dict(collections.Counter(r[6] for r in rows if r[5])))
    byp = collections.defaultdict(list)
    for r_ in rows: byp[r_[0]].append(r_)
    print('  profiles with an uncovered q-first run:', len(byp))
    print('  profiles where every uncovered q-first run is covered by the fall with owner k:', sum(all(r[2] for r in rs) for rs in byp.values()))
    print('  profiles where some uncovered q-first run is covered by the fall with owner k:', sum(any(r[2] for r in rs) for rs in byp.values()))
    bad = [r_ for r_ in rows if not (r_[1] or r_[4])]
    print('  runs covered by neither B4w-end nor any fall:', len(bad))
    if bad: print('  smallest:', min(bad, key=lambda r_: len(r_[7]))[7][:330])
    bad2 = [r_ for r_ in rows if not r_[2]]
    if bad2: print('  smallest run where the fall with owner k fails or does not exist:', min(bad2, key=lambda r_: len(r_[7]))[7][:330])
