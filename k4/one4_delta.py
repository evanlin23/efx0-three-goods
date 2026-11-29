"""Lemma Δ (k4/one4.md §10): an agent with no pick takes a displaced top.  At the state P of a run ρ:
  (Δ1)  u ∉ U has no pick in P (every good of u was taken before its turn);
  (Δ2)  d ∉ U holds its top a_d = Y_d, Y_d is a good of u, and d's second good b_d is junk in P;
  (Δ3)  F ≥ 1, where F is the number of agents h ∉ U ∪ {u, d} whose pick Y_h is a good of u that u does not rank above
        Y_d, and that no agent other than u needs in P;
  (RΔ)  some run of Phase 1 has the picks Y' with Y'_u = Y_d, Y'_d = b_d and Y'_p = Y_p for every other p (found by a
        depth-first search over legal orders that prunes as soon as an agent's pick differs from Y').
Conclusion: replaying ρ's upgrades gives P'' with omega(P'') <= omega(P) - F, and envy-free upgrades never raise it.
What the script CHECKS (it does not assume): the replayed upgrades are valid, omega(P'') <= omega(P) - F, and the
fixpoint omega is no larger.  Run on the runs no written move of k4/one4.md §2-§4, §7-§9 covers.
    python3 k4/one4_delta.py CERTS.json.gz"""
import os, sys, re, json, gzip, collections
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, 'c4tools')); sys.path.insert(0, HERE)
import c4omega1 as O, c4trace as T
import one4_psi_r as PR, one4_psi_d as PD


def realize(I, target):
    """a legal run of Phase 1 (P-steps for agents that lost a good, in any order; insertions only when no unprocessed
    agent has lost a good) whose picks are `target`, or None"""
    n = I.n
    def dfs(G, todo):
        if not todo: return []
        lost = [a for a in todo if not I.R[a] <= G]
        for p in (lost or todo):
            g = next((h for h in I.ord[p] if h in G), None)
            if g != target[p]: continue
            r = dfs(G - {g}, [a for a in todo if a != p])
            if r is not None: return [p] + r
        return None
    return dfs(frozenset(range(I.m)), list(range(n)))


def check(line):
    sets, vals, order, blocks, picks, upg, Jpost, w = O.parse(line)
    I = T.Inst(sets, vals); n = I.n; Y = [None if y < 0 else y for y in picks]
    above = lambda i: set(I.ord[i][:I.rank[i][Y[i]]]) if Y[i] is not None else set(I.R[i])
    junk = lambda g: Jpost >> g & 1
    tried = False
    for u in range(n):
        if Y[u] is not None or u in upg: continue                                              # (Δ1)
        for d in range(n):
            if d == u or d in upg or Y[d] is None or Y[d] != I.ord[d][0] or Y[d] not in I.R[u]: continue
            bd = I.ord[d][1]
            if not junk(bd): continue                                                           # (Δ2)
            newneeds = set(I.ord[u][:I.rank[u][Y[d]]])
            Fs = [h for h in range(n) if h not in (u, d) and h not in upg and Y[h] is not None and Y[h] in I.R[u]
                  and Y[h] not in newneeds and not any(Y[h] in above(i) for i in range(n) if i not in (u, h) and i not in upg)]
            if not Fs: continue                                                                 # (Δ3)
            tried = True
            target = list(Y); target[u] = Y[d]; target[d] = bd
            ordr = realize(I, target)
            if ordr is None: continue                                                           # (RΔ)
            pos = {a: k for k, a in enumerate(ordr)}
            st = T.State(I, [frozenset([y]) if y is not None else frozenset() for y in target], ['pick'] * n,
                         frozenset(range(I.m)) - {y for y in target if y is not None}, [pos[i] for i in range(n)], blocks, target)
            for k, h in sorted(upg.items()):
                B = frozenset(g_ for g_ in range(I.m) if h >> g_ & 1); g_ = next(iter(B - {Y[k]}))
                st.base[k] = frozenset([Y[k], g_]); st.kind[k] = 'upg'; st.J = st.J - {g_}
            if not st.valid(): return 'PROOF STEP FAILS: replayed upgrades invalid'
            w1 = st.omega(); w2 = T.upgrades(st, 2).omega()
            if w1 > w - len(Fs) or w2 > w1: return 'PROOF COUNT FAILS: omega %d -> %d -> %d with F = %d' % (w, w1, w2, len(Fs))
            return 'holds; F = %d, omega %d -> %d -> %d' % (len(Fs), w, w1, w2)
    return 'R-Delta fails' if tried else 'hypotheses fail'


def job(c):
    import one4_firstins as F
    out = []
    for cls, l in PR.collect_job(c):
        if PR.best(l).startswith('holds') or PD.verdict(l) == 'holds': continue
        out.append((cls, check(l), F.outcome(l), l))
    return out


if __name__ == '__main__':
    from multiprocessing import Pool
    import c4check_run
    c4check_run.build()
    print('$ python3 k4/one4_delta.py', *sys.argv[1:], flush=True)
    cs = [c for c in json.load(gzip.open(sys.argv[1], 'rt'))['cores'] if sum(len(s) == 4 for s in c['sets']) == 1]
    out = []
    with Pool(4) as pool:
        for o in pool.imap_unordered(job, cs): out += o
    print('  runs left after the written moves of k4/one4.md §2-§4, §7-§9:', len(out))
    print('  (class, Lemma Delta verdict, first-insertion outcome of k4/one4_firstins.py): count')
    Tl = collections.Counter((cls, v.split(';')[0].split(':')[0], f) for cls, v, f, _ in out)
    for k in sorted(Tl): print('   ', k, Tl[k])
    print('  F values where it holds:', dict(collections.Counter(v.split(';')[1].split(',')[0].strip() for _, v, _, _ in out if v.startswith('holds'))))
    for cls, v, f, l in out:
        if 'FAILS' in v: print('FAILURE', v, l[:300])
    print('  proof-step failures:', sum('FAILS' in v for _, v, _, _ in out))
