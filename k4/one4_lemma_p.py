"""Lemma P (k4/one4.md §30): rotating q with a two-good base lowers ω by at least one.  For every uncovered q-first run
(KCASE lines of k4/one4_qfirst.py), every need chain q = x_0 -> ... -> x_s = t to a terminal t such that t is still a
terminal after the rotation (t ∈ T′: its new pick Y_{x_{s-1}} is needed by no agent in P′), and every O ⊆ R_q ∩ J with
#O = 2: the rotated state P′ of Theorem B₄ʷ-end has ω′ <= ω - 1.  The script CHECKS the inequality (a violation would
refute the lemma), and also, whenever v_q(O) > v_q(a_q) and ω = 1, that the two-junk fallback of §21 then applies
(#J′ <= S′).  It also checks the consequence of Lemma D used in §30: in every uncovered q-first run with β = 0 and
ρ(q) <= 2, q's block has exactly one terminal other than r.
    python3 k4/one4_lemma_p.py CERTS.json.gz"""
import os, sys, json, gzip, itertools, collections
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, 'c4tools')); sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'k3'))
import one4_other_rot as OR, one4_deficit as DF
from one4_qfirst import runs


def check(l):
    sets, vals, order, blocks, I, v, Y, upg, base, J, w = OR.state(l)
    n, m = I.n, I.m
    q = next(i for i in range(n) if len(sets[i]) == 4)
    nd = [OR.needs(I, v, i, base[i], i in upg) for i in range(n)]
    NA = set().union(*nd)
    fz = {i for i in range(n) if len(base[i]) == 1 and next(iter(base[i])) in NA}
    Tm = [i for i in range(n) if i not in upg and i not in fz]
    S = sum(0 if i in fz else max(0, 2 - len(base[i])) for i in range(n))
    aq = I.ord[q][0]
    chains = []
    def rec(ch):
        z = ch[-1]
        if len(ch) > 1 and z in Tm: chains.append(list(ch)); return
        if len(ch) > 1 and z not in fz: return
        for u in range(n):
            if u in ch or u in upg or Y[z] is None or Y[z] not in nd[u]: continue
            rec(ch + [u])
    rec([q])
    out = collections.Counter()
    for ch in chains:
        t = ch[-1]
        b2 = list(base)
        for i in range(1, len(ch)): b2[ch[i]] = frozenset([Y[ch[i - 1]]])
        for Oq in itertools.combinations(sorted(I.R[q] & set(J)), 2):
            b3 = list(b2); b3[q] = frozenset(Oq)
            nd2 = [nd[i] if i in upg else (set() if i == q else OR.needs(I, v, i, b3[i], False)) for i in range(n)]
            NA2 = set().union(*nd2)
            if next(iter(b3[t])) in NA2: continue                          # t must stay a terminal
            S2 = sum(0 if (i in upg or i == q or (len(b3[i]) == 1 and next(iter(b3[i])) in NA2)) else max(0, 2 - len(b3[i]))
                     for i in range(n))
            J2 = set(range(m)) - set().union(*b3)
            w2 = len(J2) - S2
            out['omega\' <= omega - 1' if w2 <= w - 1 else 'VIOLATION'] += 1
            if w == 1 and v[q][Oq[0]] + v[q][Oq[1]] > v[q][aq]:
                out['omega = 1, valid O: fallback applies' if len(J2) <= S2 else 'FALLBACK VIOLATION'] += 1
    rq, t0, beta, ds, bound = DF.deficit(l)
    if beta == 0 and rq <= 2: out['beta = 0, rho <= 2: #T0 = %d' % t0] += 1
    return out


def job(c):
    out = collections.Counter(); bad = []
    for cls, l in runs(c, ['-Q']):
        o = check(l); out.update(o)
        if o['VIOLATION'] or o['FALLBACK VIOLATION']: bad.append(l)
    return out, bad


if __name__ == '__main__':
    from multiprocessing import Pool
    import c4check_run
    c4check_run.build()
    print('$ python3 k4/one4_lemma_p.py', *sys.argv[1:], flush=True)
    cs = [c for c in json.load(gzip.open(sys.argv[1], 'rt'))['cores'] if sum(len(s) == 4 for s in c['sets']) == 1]
    T = collections.Counter(); Bd = []
    with Pool(4) as pool:
        for o, b in pool.imap_unordered(job, cs): T.update(o); Bd += b
    print('  (chain, O) pairs and runs checked:')
    for k_, c_ in sorted(T.items()): print('   ', k_, c_)
    print('  runs with a violation:', len(Bd))
    for l in Bd[:5]: print('  VIOLATION', l[:300])
