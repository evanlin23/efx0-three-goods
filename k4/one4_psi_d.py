"""Lemma Ψᵈ (k4/one4.md §9): Lemma Ψ's fall chain from x's top combined with a displaced top: an agent z whose top is
the pick of an agent d that holds its own top takes it, and d falls to its second good.  Hypotheses checked at the state
P of a run ρ (KCASE lines of k4/c4check.c -X -Y):
  (Ψ1), (Ψ2)  as in Lemma Ψ (k4/c4one.md §6) for x and its fall chain y_0, ..., y_k (ending at g_k, junk in P or Y_x);
  (D1)  d, z are off the chain, ≠ x, not processed before x's block; d holds its top a_d = Y_d; z is frozen in P and
        its top is a_z = Y_d;
  (D2)  no agent other than x, z and the y_i ranks Y_z above its Phase 1 pick;
  (D3)  d's second good b_d is junk in P or equal to Y_x, and b_d ≠ g_k;
  (Rᵈ)  some order ≺ of the agents other than x and the y_i makes "ρ's prefix; x; y_0..y_k; ≺" a run of Phase 1, with
        z ≺ d, and for every other p: w ≺ p whenever p ranks Y_w above Y_p (w ≠ d), z ≺ p whenever p ranks Y_d above
        Y_p (depth-first search, ρ's relative order first).
What the script then CHECKS (it does not assume): ρ' gives x -> a_x, y_i -> g_i, z -> Y_d, d -> b_d, everyone else
unchanged; ρ's upgrades replay validly; omega <= omega(P) - 1 before further upgrades, and after envy-free upgrades to
a fixpoint (c4trace).  Run on the runs no written move of k4/one4.md §2-§4, §7-§8 covers.
    python3 k4/one4_psi_d.py CERTS.json.gz"""
import os, sys, re, json, gzip, collections
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, 'c4tools')); sys.path.insert(0, HERE)
import c4omega1 as O, c4trace as T
from one4_psi_u import run_auto
import one4_psi_r as PR


def order_d(I, head, rest, Y, above, z, d):
    """(Rᵈ) by depth-first search; returns an order of `rest` or None."""
    G0 = set(range(I.m))
    for a in head:
        g = next((h for h in I.ord[a] if h in G0), None)
        if g is not None: G0.discard(g)
    def preds(p):
        if p == z: return set()
        if p == d: return {z}
        out = {w for w in rest if w != p and w != d and Y[w] is not None and Y[w] in above(p)}
        if Y[d] in above(p): out.add(z)
        return out
    P = {p: preds(p) for p in rest}
    def dfs(G, todo):
        if not todo: return []
        lost = [a for a in todo if not I.R[a] <= G]
        for p in todo:
            if lost and p not in lost: continue
            if P[p] & set(todo): continue
            g = next((h for h in I.ord[p] if h in G), None)
            r = dfs(G - {g}, [a for a in todo if a != p])
            if r is not None: return [p] + r
        return None
    return dfs(G0, list(rest))


def check(line, x):
    sets, vals, order, blocks, picks, upg, Jpost, w = O.parse(line)
    I = T.Inst(sets, vals); n = I.n; Y = [None if y < 0 else y for y in picks]
    above = lambda i: set(I.ord[i][:I.rank[i][Y[i]]]) if Y[i] is not None else set(I.R[i])
    junk = lambda g: Jpost >> g & 1
    if x in upg or Y[x] is None or Y[x] == I.ord[x][0]: return 'Psi1 fails'
    yx, ax = Y[x], I.ord[x][0]
    if any(yx in above(i) for i in range(n) if i != x): return 'Psi1 fails'
    holder = {Y[i]: i for i in range(n) if Y[i] is not None}
    if ax not in holder: return 'Psi2 fails'
    NA = set().union(*[above(i) for i in range(n) if i not in upg])
    chain, cur = [], holder[ax]
    while True:
        if cur in chain or cur == x or cur in upg or blocks[cur] != blocks[x] or Y[cur] not in NA: return 'Psi2 fails'
        chain.append(cur)
        gone = {Y[c] for c in chain}
        g = next((h for h in I.ord[cur] if h not in gone), None)
        if g is None: return 'Psi2 fails'
        if g == yx or junk(g): break
        if g not in holder: return 'Psi2 fails'
        cur = holder[g]
    gk = g
    frozen = lambda i: Y[i] is not None and Y[i] in NA and i not in upg
    prefix = [a for a in order if blocks[a] < blocks[x]]
    pairs = []
    for d in range(n):
        if d == x or d in chain or d in prefix or d in upg or Y[d] != I.ord[d][0]: continue
        bd = I.ord[d][1]
        if not (junk(bd) or bd == yx) or bd == gk: continue                                   # (D3)
        for z in range(n):
            if z in (x, d) or z in chain or z in prefix or not frozen(z) or I.ord[z][0] != Y[d]: continue  # (D1)
            if any(Y[z] in above(i) for i in range(n) if i not in (x, z) and i not in chain): continue    # (D2)
            pairs.append((z, d))
    if not pairs: return 'D fails'
    head = prefix + [x] + chain
    rest = [a for a in order if a not in head]
    for z, d in pairs:
        tail = order_d(I, head, rest, Y, above, z, d)
        if tail is None: continue
        Y2 = run_auto(I, head + tail)
        if isinstance(Y2, str): return 'PROOF STEP 1 FAILS: the (Rd) order is not a run: ' + Y2
        want = list(Y); want[x] = ax; want[z] = Y[d]; want[d] = I.ord[d][1]
        for i_, c in enumerate(chain): want[c] = Y[chain[i_ + 1]] if i_ + 1 < len(chain) else gk
        if Y2 != want: return 'PROOF STEP 1 FAILS: picks %s, expected %s' % (Y2, want)
        pos = {a: k for k, a in enumerate(order)}
        st = T.State(I, [frozenset([y]) if y is not None else frozenset() for y in Y2], ['pick'] * n,
                     frozenset(range(I.m)) - {y for y in Y2 if y is not None}, [pos[i] for i in range(n)], blocks, Y2)
        for k, h in sorted(upg.items()):
            B = frozenset(g_ for g_ in range(I.m) if h >> g_ & 1); g_ = next(iter(B - {Y[k]}))
            st.base[k] = frozenset([Y2[k], g_]); st.kind[k] = 'upg'; st.J = st.J - {g_}
        if not st.valid(): return 'PROOF STEP 2 FAILS: replayed upgrades invalid'
        w1 = st.omega(); w2 = T.upgrades(st, 2).omega()
        if w1 > w - 1 or w2 > w1: return 'PROOF COUNT FAILS: omega %d -> %d -> %d' % (w, w1, w2)
        return 'holds; omega %d -> %d -> %d' % (w, w1, w2)
    return 'Rd fails'


def verdict(l):
    n = len(json.loads(re.search(r'sets=(\S+)', l).group(1)))
    vs = [check(l, x) for x in range(n)]
    ok = [v for v in vs if v.startswith('holds')]
    if ok: return 'holds'
    bad = [v for v in vs if 'FAILS' in v]
    if bad: return bad[0]
    return 'Rd fails' if 'Rd fails' in vs else ('D fails' if 'D fails' in vs else 'Psi1/Psi2 fail')


def job(c):
    import one4_firstins as F
    return [(cls, verdict(l), F.outcome(l), l) for cls, l in PR.collect_job(c) if not PR.best(l).startswith('holds')]


if __name__ == '__main__':
    from multiprocessing import Pool
    import c4check_run
    c4check_run.build()
    print('$ python3 k4/one4_psi_d.py', *sys.argv[1:], flush=True)
    cs = [c for c in json.load(gzip.open(sys.argv[1], 'rt'))['cores'] if sum(len(s) == 4 for s in c['sets']) == 1]
    out = []
    with Pool(4) as pool:
        for o in pool.imap_unordered(job, cs): out += o
    print('  runs left after the written moves of k4/one4.md §2-§4, §7-§8:', len(out))
    print('  (class, Lemma Psi-d verdict, first-insertion outcome of k4/one4_firstins.py): count')
    Tl = collections.Counter((cls, v.split(':')[0], f) for cls, v, f, _ in out)
    for k in sorted(Tl): print('   ', k, Tl[k])
    for cls, v, f, l in out:
        if 'FAILS' in v: print('FAILURE', v, l[:300])
    print('  total by verdict:', dict(collections.Counter(v.split(':')[0] for _, v, _, _ in out)))
    print('  proof-step failures:', sum('FAILS' in v for _, v, _, _ in out))
