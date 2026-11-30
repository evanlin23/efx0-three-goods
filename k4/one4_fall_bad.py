"""Lemma F⁺ (the fall in LB⁺'s bad case; k4/one4.md §34).  For each uncovered q-first run (KCASE lines), with r, W_r,
T_0, k*, β and π_x as in §29, check the hypotheses of Lemma F⁺:
  (G-a) q holds a_q, β = 1 (k* ≠ q exposed and frozen, every need chain from k* ends at r), T_0 ≠ ∅;
  (G-b) the fall of a frozen k ≠ q whose pick r needs (r takes Y_k, r's base is released, k holds O = R_k ∩ W_r) gives a
        valid state P′ ((V1), (V2)) in which k is free, and some agent f ≠ k frozen in P is free in P′;
  (G-c) r holds a pick Y_r ∉ O, and some g′ ∈ π_{k*} ∖ O has v_q(R_q ∩ (W_r ∖ {Y_r, g′})) <= v_q(a_q);
  (G-d) no agent other than r that is free in P is frozen in P′, and every free agent of P other than r and k that is
        exposed w.r.t. W_r has at most one good of R_x in O.
Conclusion: owner k of P′ is valid.  Second branch (lbplus_rotation): LB⁺'s rotation k* -> ... -> r with k* taking
{b_k*, c_k*}, valid with ω′ <= 0, so the completion with no owner is EFX₀ (checked by raw_efx0).  The script CHECKS the conclusion with Theorem Φ's exact owner test for that fall
(k4/one4_fall.falls, whose completions are confirmed by raw_efx0), and tallies over the runs.  With --n6 it reads the
KCASE lines of the n = 6 sample (results/k4_one4_n6_sample_inputs.json.gz) instead of a certificate file, and reports
the 9 runs of the case-split hole of §33 separately.
    python3 k4/one4_fall_bad.py CERTS.json.gz
    python3 k4/one4_fall_bad.py --n6"""
import os, sys, json, gzip, itertools, collections, re
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, 'c4tools')); sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'k3'))
import one4_other_rot as OR, one4_deficit as DF, one4_fall as FA
import one4_b4w_end as B, one4_shared as SH, one4_fall_f1 as FF, one4_shared_plus as SP, one4_b4w_end_fallback as FB
from one4_qfirst import runs


def val(v, i, S): return sum(v[i].get(g, 0) for g in S)


def lemma_fplus(l):
    sets, vals, order, blocks, I, v, Y, upg, base, J, w = OR.state(l)
    n, m = I.n, I.m
    q = next(i for i in range(n) if len(sets[i]) == 4)
    aq = I.ord[q][0]
    if Y[q] != aq: return 'G-a fails', None
    rq, t0, beta, ds, bound = DF.deficit(l)
    if beta != 1 or t0 < 1: return 'G-a fails', None
    nd = [OR.needs(I, v, i, base[i], i in upg) for i in range(n)]
    NA = set().union(*nd)
    fz = {i for i in range(n) if len(base[i]) == 1 and next(iter(base[i])) in NA}
    r = max((i for i in range(n) if i not in upg), key=lambda i: order.index(i))
    if Y[r] is None: return 'G-c fails', None
    lead = {}
    for a in order: lead.setdefault(blocks[a], a)
    ks = lead[blocks[r]]
    Wr = set(J) | {Y[r]}
    pik = [g for g in I.ord[ks][1:3] if g in J]
    verdict = 'G-b fails'
    for k in sorted(fz - {q}):
        if Y[k] not in nd[r]: continue
        Ok = frozenset(I.R[k] & Wr)
        b2 = list(base); b2[r] = frozenset([Y[k]]); b2[k] = Ok
        nd2 = [nd[i] if i in upg else ({x for x in I.R[k] if x not in Ok and (not Ok or v[k][x] > val(v, k, Ok))} if i == k
               else OR.needs(I, v, i, b2[i], False)) for i in range(n)]
        NA2 = set().union(*nd2)
        held = set().union(*b2); J2 = set(range(m)) - held
        if J2 & NA2 or any(len(b2[i]) >= 2 and b2[i] & NA2 for i in range(n)): continue
        fz2 = {i for i in range(n) if len(b2[i]) == 1 and next(iter(b2[i])) in NA2}
        if k in fz2 or not Ok and False: continue
        freed = [i for i in fz if i != k and i not in fz2]
        if not freed: continue
        if any(i not in fz and i not in upg and i != r and i in fz2 for i in range(n)): continue      # (G-d): no new freeze
        Wr_s = sorted(Wr)
        from one4_b4w_end import threatened as _thr
        if any(i not in fz and i not in upg and i not in (r, k) and len(I.R[i] & Ok) > 1 and _thr(I, i, Wr_s, sorted(base[i]))
               for i in range(n)): continue                                                              # (G-d): Lemma 2₄
        verdict = 'G-c fails'
        if Y[r] in Ok: continue
        for gp in pik:
            if gp in Ok: continue
            if val(v, q, I.R[q] & (Wr - {Y[r], gp})) <= v[q][aq]:
                return 'holds', k
    return verdict, None


def lbplus_rotation(l):
    """LB⁺'s rotation (k4/c4.md §4, Theorem B₄(a)): k* -> ... -> r a need chain, chain agents move up, r's pick is
    released, k* takes O = {b_k*, c_k*} ⊆ J ∪ B_r.  Returns 'holds' if some chain gives a valid P′ with ω′ <= 0 and the
    completion with no owner (J′ into the slots) is EFX₀ by raw_efx0 (a proof failure raises); else a reason."""
    import k3algo as K
    sets, vals, order, blocks, I, v, Y, upg, base, J, w = OR.state(l)
    n, m = I.n, I.m
    q = next(i for i in range(n) if len(sets[i]) == 4)
    nd = [OR.needs(I, v, i, base[i], i in upg) for i in range(n)]
    NA = set().union(*nd)
    fz = {i for i in range(n) if len(base[i]) == 1 and next(iter(base[i])) in NA}
    r = max((i for i in range(n) if i not in upg), key=lambda i: order.index(i))
    lead = {}
    for a in order: lead.setdefault(blocks[a], a)
    ks = lead[blocks[r]]
    if ks == q or ks not in fz or len(sets[ks]) != 3: return 'no k*'
    O = frozenset(I.ord[ks][1:3])
    if not O <= (set(J) | set(base[r])): return 'pair not in W_r'
    chains = []
    def rec(ch):
        z = ch[-1]
        if z == r and len(ch) > 1: chains.append(list(ch)); return
        if len(ch) > 1 and z not in fz: return
        for u in range(n):
            if u in ch or u in upg or Y[z] is None or Y[z] not in nd[u]: continue
            rec(ch + [u])
    rec([ks])
    for ch in chains:
        b2 = list(base)
        for i in range(1, len(ch)): b2[ch[i]] = frozenset([Y[ch[i - 1]]])
        b2[ks] = O
        up2 = set(upg) | {ks}
        nd2 = [nd[i] if i in upg else ({x for x in I.R[ks] if x not in O and v[ks][x] > val(v, ks, O)} if i == ks
               else OR.needs(I, v, i, b2[i], False)) for i in range(n)]
        NA2 = set().union(*nd2)
        held = set().union(*b2); J2 = sorted(set(range(m)) - held)
        if set(J2) & NA2 or any(len(b2[i]) >= 2 and b2[i] & NA2 for i in range(n)): continue
        fz2 = {i for i in range(n) if len(b2[i]) == 1 and next(iter(b2[i])) in NA2}
        cap2 = {i: (0 if (i in fz2 or i in up2) else max(0, 2 - len(b2[i]))) for i in range(n)}
        if len(J2) > sum(cap2.values()): continue
        X = [None] * m
        for i in range(n):
            for g in b2[i]: X[g] = i
        left = dict(cap2)
        for g in J2:
            y = next(i for i in range(n) if left[i] > 0); X[g] = y; left[y] -= 1
        if not K.raw_efx0(n, m, v, X): raise RuntimeError('PROOF FAILS (LB+ rotation, no owner): ' + l)
        return 'holds'
    return 'no chain with valid P′ and ω′ <= 0'


def classify(l):
    v_, k = lemma_fplus(l)
    if v_ == 'holds':
        st, fs = FA.falls(l)
        ok = any(x[0] == k and isinstance(x[2], set) and 'k' in x[2] and x[3] for x in fs)
        return v_, ok
    return v_, None


def in_hole(l):
    if B.count_form(l) == 'count holds': return False
    if SH.lemma_s(l) == 'holds' or FF.lemma_f(l) == 'holds' or SP.hyp(l)[0]: return False
    return 'holds' not in FB.analyse(l)[1]


def job(c):
    out = collections.Counter(); bad = []
    for cls, l in runs(c, ['-Q']):
        v_, ok = classify(l)
        out[v_] += 1
        out['LB+ rotation ' + lbplus_rotation(l)] += 1
        if v_ == 'holds' and not ok: bad.append(l)
    return out, bad


if __name__ == '__main__':
    import c4check_run
    c4check_run.build()
    print('$ python3 k4/one4_fall_bad.py', *sys.argv[1:], flush=True)
    T = collections.Counter(); Bd = []
    if sys.argv[1] == '--n6':
        d = json.load(gzip.open(os.path.join(HERE, '..', 'results', 'k4_one4_n6_sample_inputs.json.gz'), 'rt'))
        U = {}
        for c in d['cores']:
            for h in c.get('hits', []):
                for l in h['kcase']: U.setdefault(re.sub(r' upg=.*', '', l), l)
        H = collections.Counter()
        for l in U.values():
            v_, ok = classify(l)
            T[v_] += 1
            if v_ == 'holds' and not ok: Bd.append(l)
            if in_hole(l): H[(v_, ok, 'LB+ rotation ' + lbplus_rotation(l))] += 1
        print('  n = 6 sample: distinct uncovered q-first runs', len(U))
        print('  the 9 runs of the case-split hole (§33): (Lemma F+ verdict, conclusion confirmed, LB+ rotation with omega\' <= 0):')
        for k_, c_ in sorted(H.items(), key=str): print('   ', k_, c_)
        R = collections.Counter(lbplus_rotation(l) for l in U.values())
        print('  LB+ rotation with omega\' <= 0 (no owner) over all n = 6 sampled runs:', dict(R))
    else:
        from multiprocessing import Pool
        cs = [c for c in json.load(gzip.open(sys.argv[1], 'rt'))['cores'] if sum(len(s) == 4 for s in c['sets']) == 1]
        with Pool(int(os.environ.get('WORKERS', '2'))) as pool:
            for o, b in pool.imap_unordered(job, cs): T.update(o); Bd += b
    print('  Lemma F+ hypotheses over the uncovered q-first runs:', dict(T))
    print('  hypotheses hold but owner k not valid (violations):', len(Bd))
    for l in Bd[:5]: print('  VIOLATION', l[:300])
