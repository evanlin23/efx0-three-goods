"""Theorem Φ (k4/one4.md §24): a rotation of any frozen agent, with any owner that is free after it.  For each uncovered
q-first run of the profiles that the q-first route of §22 misses (k4/one4_other_rot.py), check the HYPOTHESES of
Theorem Φ directly (no completion search):
  a frozen agent k ≠ q holding a pick; a need chain k = x_0 -> ... -> x_s = t to a terminal t; a nonempty base
  O ⊆ R_k ∩ (J ∪ B_t); the rotated state P' (x_i takes Y_{x_{i-1}}, B_t released, k holds O; the needs of a pick are
  the goods ranked above it, of O the goods of R_k worth more than O, of an envy-free upgraded agent of P unchanged);
  (V1) J' ∩ NA' = ∅ and (V2) every base of two goods avoids NA';
  an owner o that is free in P';
  (c') some C' ⊆ J' with |C'| <= S' - cap'(o) leaves no agent j ≠ o other than the envy-free upgraded agents of P
       threatened by X_o = B'_o ∪ (J' ∖ C') with its base B'_j.
Theorem Φ says the completion is then EFX₀; the script also confirms each such completion with k3algo.raw_efx0 (an
independent check of the theorem on these runs).  Prints the number of profiles covered, by the shape of the rotation.
    python3 k4/one4_rot_owner.py CERTS.json.gz"""
import os, sys, re, json, gzip, itertools, collections, subprocess
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, 'c4tools')); sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'k3'))
import k3algo as K
import one4_other_rot as OR
from one4_b4w_end import threatened


def val(v, i, S): return sum(v[i].get(g, 0) for g in S)


def theorem_phi(l):
    """list of (shape, witness) for which the hypotheses of Theorem Φ hold, each confirmed EFX₀ by raw_efx0"""
    sets, vals, order, blocks, I, v, Y, upg, base, J, w = OR.state(l)
    n, m = I.n, I.m
    q = next(i for i in range(n) if len(sets[i]) == 4)
    nd = [OR.needs(I, v, i, base[i], i in upg) for i in range(n)]
    NA = set().union(*nd)
    Fz = {i for i in range(n) if i not in upg and Y[i] is not None and Y[i] in NA}
    Tm = [i for i in range(n) if i not in upg and i not in Fz]
    r = max((i for i in Tm if nd[i]), key=lambda i: order.index(i), default=None)
    role = lambda x: 'q' if x == q else ('r' if x == r else ('frozen' if x in Fz else ('terminal' if x in Tm else 'upgraded')))
    out = []
    def rec(ch):
        z = ch[-1]
        if len(ch) > 1 and z in Tm: chains.append(list(ch)); return
        if len(ch) > 1 and z not in Fz: return
        for u in range(n):
            if u in ch or u in upg or Y[z] is None or Y[z] not in nd[u]: continue
            rec(ch + [u])
    for k in sorted(Fz - {q}):
        chains = []; rec([k])
        for ch in chains:
            t = ch[-1]
            Wt = set(J) | set(base[t])
            avail = sorted(I.R[k] & Wt)
            for kk in range(len(avail), 0, -1):
                for Ok in itertools.combinations(avail, kk):
                    b2 = list(base)
                    for i in range(1, len(ch)): b2[ch[i]] = frozenset([Y[ch[i - 1]]])
                    b2[k] = frozenset(Ok)
                    pick = lambda i: i not in upg and i != k
                    nd2 = []
                    for i in range(n):
                        if i in upg: nd2.append(nd[i])
                        elif i == k: nd2.append({x for x in I.R[k] if x not in b2[k] and v[k][x] > val(v, k, b2[k])})
                        else: nd2.append(OR.needs(I, v, i, b2[i], False))
                    NA2 = set().union(*nd2)
                    held = set().union(*b2); J2 = set(range(m)) - held
                    if J2 & NA2: continue                                                     # (V1)
                    if any(len(b2[i]) >= 2 and b2[i] & NA2 for i in range(n)): continue       # (V2)
                    fz2 = {i for i in range(n) if len(b2[i]) == 1 and next(iter(b2[i])) in NA2}
                    cap2 = {i: (0 if i in fz2 else max(0, 2 - len(b2[i]))) for i in range(n)}
                    S2 = sum(cap2.values())
                    for o in range(n):
                        if o in fz2: continue                                                 # owner free in P'
                        if o != k and len(b2[k]) > 2: continue
                        room = S2 - cap2[o]
                        Jl = sorted(J2)
                        hit = None
                        for c_ in range(min(room, len(Jl)), -1, -1):
                            for C in itertools.combinations(Jl, c_):
                                Xo = sorted(set(b2[o]) | (set(Jl) - set(C)))
                                if not any(threatened(I, j, Xo, sorted(b2[j])) for j in range(n) if j != o and j not in upg):
                                    hit = C; break
                            if hit is not None: break
                        if hit is None: continue
                        # the completion: C' into the slots of agents other than o, the rest to o
                        X = [None] * m
                        for i in range(n):
                            for g in b2[i]: X[g] = i
                        left = {i: cap2[i] for i in range(n) if i != o}
                        for g in hit:
                            x = next(i for i in left if left[i] > 0); X[g] = x; left[x] -= 1
                        for g in Jl:
                            if X[g] is None: X[g] = o
                        if not K.raw_efx0(n, m, v, X):
                            out.append(('PROOF FAILS', dict(ch=ch, O=Ok, o=o, C=hit))); continue
                        shape = ('s=%d' % (len(ch) - 1), 't=%s' % role(t), '|O|=%d%s' % (kk, ' all' if kk == len(avail) else ''),
                                 'owner=%s' % ('k' if o == k else role(o)))
                        out.append((shape, dict(ch=ch, O=Ok, o=o, C=hit)))
    return out


def job(c):
    out = []
    for vv, res in OR.job(c):
        out.append((vv, [(l, theorem_phi(l)) for l, _ in res]))
    return out


if __name__ == '__main__':
    from multiprocessing import Pool
    import c4check_run
    c4check_run.build()
    print('$ python3 k4/one4_rot_owner.py', *sys.argv[1:], flush=True)
    cs = [c for c in json.load(gzip.open(sys.argv[1], 'rt'))['cores'] if sum(len(s) == 4 for s in c['sets']) == 1]
    prof = []
    with Pool(4) as pool:
        for o in pool.imap_unordered(job, cs): prof += o
    print('  profiles covered by neither the theorems nor B4w-end (b\'):', len(prof))
    cov = [any(sh != 'PROOF FAILS' for _, rs in res for sh, _ in rs) for _, res in prof]
    print('  of which some uncovered q-first run satisfies the hypotheses of Theorem Phi:', sum(cov))
    print('  proof failures (hypotheses hold, completion not EFX0):', sum(sh == 'PROOF FAILS' for _, res in prof for _, rs in res for sh, _ in rs))
    P = collections.Counter(); ex = {}
    for vv, res in prof:
        seen = set()
        for l, rs in res:
            for sh, wt in rs:
                if sh == 'PROOF FAILS': continue
                if sh not in seen: seen.add(sh); P[sh] += 1
                if sh not in ex or len(l) < len(ex[sh][0]): ex[sh] = (l, wt)
    print('  shapes (chain length, chain end, |O|, owner): profiles')
    for sh, k_ in sorted(P.items(), key=lambda t: -t[1]): print('   ', ' '.join(sh), ':', k_)
    S1 = sum(any(sh != 'PROOF FAILS' and sh[0] == 's=1' and sh[1] == 't=r' and sh[3] == 'owner=k' for _, rs in res for sh, _ in rs) for _, res in prof)
    print('  profiles covered with s = 1, t = r and owner k (the fall of k):', S1)
    for sh, (l, wt) in sorted(ex.items(), key=lambda t: -P[t[0]]):
        print('  EXAMPLE', ' '.join(sh), '|', wt, '|', l[:330])
    for vv, res in prof:
        if not any(sh != 'PROOF FAILS' for _, rs in res for sh, _ in rs): print('  NOT COVERED', res[0][0][:330])
