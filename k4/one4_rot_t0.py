"""Lemma B (rotating q through t₀'s pick; k4/one4.md §38).  For every uncovered q-first run (KCASE lines; --n6: the
n = 6 sample of §33), with r, W_r, E_r, T_0, k* as in §29, check the hypotheses:
  (B-a) q holds a_q, is frozen, and has no need chain to r; T_0 = {t₀};
  (B-b) O := R_q ∩ W_{t₀} contains Y_{t₀}, has at most one good of J, and v_q(O) > v_q(a_q);
  (B-c) every agent x ∉ U, x ∉ {q, t₀}, threatened by W_{t₀} = J ∪ B_{t₀} with its base is in E_r.
Conclusion: rotating q along a need chain q -> ... -> w -> t₀ with Y_w needed by t₀ alone, q taking O, makes q a valid
owner.  The script BUILDS the completion of the proof (each free exposed agent's slot first with its best junk good,
then one good h_x ∈ {b_x, c_x} ∖ O per frozen exposed agent into the slots, k*'s into r's slot, the rest to q) and checks
it with k3algo.raw_efx0.
    python3 k4/one4_rot_t0.py CERTS.json.gz
    python3 k4/one4_rot_t0.py --n6"""
import os, sys, json, gzip, itertools, collections, re
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, 'c4tools')); sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'k3'))
import k3algo as K
import one4_other_rot as OR
from one4_b4w_end import threatened
from one4_qfirst import runs


def val(v, i, S): return sum(v[i].get(g, 0) for g in S)


def lemma_b(l):
    sets, vals, order, blocks, I, v, Y, upg, base, J, w = OR.state(l)
    n, m = I.n, I.m
    q = next(i for i in range(n) if len(sets[i]) == 4)
    aq = I.ord[q][0]
    nd = [OR.needs(I, v, i, base[i], i in upg) for i in range(n)]
    NA = set().union(*nd)
    fz = {i for i in range(n) if len(base[i]) == 1 and next(iter(base[i])) in NA}
    Tm = [i for i in range(n) if i not in upg and i not in fz]
    r = max((i for i in range(n) if i not in upg), key=lambda i: order.index(i))
    if Y[q] != aq or q not in fz: return 'B-a fails'
    T0 = [t for t in Tm if blocks[t] == blocks[q] and t != r]
    if len(T0) != 1: return 'B-a fails'
    t0 = T0[0]
    chains = []
    def rec(ch):
        z = ch[-1]
        if len(ch) > 1 and z in Tm: chains.append(list(ch)); return
        if len(ch) > 1 and z not in fz: return
        for u in range(n):
            if u in ch or u in upg or Y[z] is None or Y[z] not in nd[u]: continue
            rec(ch + [u])
    rec([q])
    if any(ch[-1] == r for ch in chains): return 'B-a fails'
    if Y[t0] is None: return 'B-b fails'
    Wt = set(J) | {Y[t0]}
    O = frozenset(I.R[q] & Wt)
    if Y[t0] not in O or len(O & set(J)) > 1 or val(v, q, O) <= v[q][aq]: return 'B-b fails'
    Wr = sorted(set(J) | set(base[r]))
    Er = {x for x in range(n) if x != r and x not in upg and threatened(I, x, Wr, sorted(base[x]))}
    Wts = sorted(Wt)
    if any(x not in upg and x not in (q, t0) and x not in Er and threatened(I, x, Wts, sorted(base[x])) for x in range(n)):
        return 'B-c fails'
    # the chain of (s1′): its last good needed by t0 alone
    ch = next((c for c in chains if c[-1] == t0 and not any(Y[c[-2]] in nd[i] for i in range(n) if i != t0 and i not in upg)), None)
    if ch is None: return 'PROOF FAILS (no (s1′) chain)'
    b2 = list(base)
    for i in range(1, len(ch)): b2[ch[i]] = frozenset([Y[ch[i - 1]]])
    b2[q] = O
    nd2 = [nd[i] if i in upg else (set() if i == q else OR.needs(I, v, i, b2[i], False)) for i in range(n)]
    NA2 = set().union(*nd2)
    fz2 = {i for i in range(n) if i != q and len(b2[i]) == 1 and next(iter(b2[i])) in NA2}
    cap2 = {i: (0 if (i in fz2 or i in upg or i == q) else max(0, 2 - len(b2[i]))) for i in range(n)}
    J2 = sorted(set(range(m)) - set().union(*b2))
    X = [None] * m
    for i in range(n):
        for g in b2[i]: X[g] = i
    left = dict(cap2)
    Et = [x for x in range(n) if x not in upg and x != q and threatened(I, x, Wts, sorted(b2[x]))]
    for x in Et:
        if x in fz2: continue
        g = next((g for g in I.ord[x] if g in J2 and X[g] is None), None)
        if g is not None and left[x] > 0: X[g] = x; left[x] -= 1
    for x in Et:
        if x not in fz2: continue
        h = next((g for g in I.ord[x][1:3] if g in J2 and g not in O), None)
        if h is None: return 'PROOF FAILS (no kept-out good)'
        if X[h] is None:
            y = r if left.get(r, 0) > 0 else next((i for i in range(n) if left[i] > 0), None)
            if y is None: return 'PROOF FAILS (no slot)'
            X[h] = y; left[y] -= 1
    for g in J2:
        if X[g] is None: X[g] = q
    v_ = [dict(zip(s, x)) for s, x in zip(sets, vals)]
    return 'holds' if K.raw_efx0(n, m, v_, X) else 'PROOF FAILS (not EFX0)'


def job(c):
    out = collections.Counter(); bad = []
    for cls, l in runs(c, ['-Q']):
        x = lemma_b(l); out[x] += 1
        if 'FAILS (' in x: bad.append((x, l))
    return out, bad


if __name__ == '__main__':
    import c4check_run
    c4check_run.build()
    print('$ python3 k4/one4_rot_t0.py', *sys.argv[1:], flush=True)
    T = collections.Counter(); Bd = []
    if sys.argv[1] == '--n6':
        d = json.load(gzip.open(os.path.join(HERE, '..', 'results', 'k4_one4_n6_sample_inputs.json.gz'), 'rt'))
        U = {}
        for c in d['cores']:
            for h in c.get('hits', []):
                for l in h['kcase']: U.setdefault(re.sub(r' upg=.*', '', l), l)
        for l in U.values():
            x = lemma_b(l); T[x] += 1
            if 'FAILS (' in x: Bd.append((x, l))
    else:
        from multiprocessing import Pool
        cs = [c for c in json.load(gzip.open(sys.argv[1], 'rt'))['cores'] if sum(len(s) == 4 for s in c['sets']) == 1]
        with Pool(int(os.environ.get('WORKERS', '3'))) as pool:
            for o, b in pool.imap_unordered(job, cs): T.update(o); Bd += b
    print('  uncovered q-first runs by Lemma B verdict:', dict(T))
    print('  proof failures:', len(Bd))
    for x, l in Bd[:5]: print('  ', x, l[:300])
