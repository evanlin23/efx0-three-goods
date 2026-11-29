"""Lemma Ψᴿ (k4/one4.md §7): Lemma Ψ (k4/c4one.md §6, the falling chain from x's top) with (Ψ5) replaced by the
realization hypothesis (R) of Lemma Ψᵘ: the order
    ρ's prefix before x's block β;  x;  y_0, ..., y_k;  every other agent in ρ's relative order
is a run of Phase 1 (at each step where the processed agent has lost no good, no unprocessed agent has lost a good).
The lemma's Step 1 is Lemma Ψᵘ's picks argument with no grabber; its count is Lemma Ψ's (variant 'Psi'), Lemma Ψ⁺⁺'s
((Ψ4) replaced by (C), variant 'Psi++'), Lemma Ψ⁺'s ((Ψ3)/(Ψ4) replaced by (C), y_k not upgraded, variant 'Psi+') or
Lemma Ψ_q's (y_k = q, no (Ψ3)/(Ψ4), y_k not upgraded, q ends unfrozen, variant 'Psi_q').

Hypotheses checked at the state P of a run ρ (LB's key, as written by k4/c4check.c -X -Y KCASE lines):
  (Ψ1)  x not upgraded, Y_x below a_x, no agent other than x ranks Y_x above its Phase 1 pick;
  (Ψ2)  the fall chain y_0 (holder of a_x), ..., y_k lies in β, is never upgraded, is frozen in P, never returns and
        never reaches x; g_k is junk in P or equals Y_x;
  count hypotheses of the variant;  (R).
What the script then CHECKS (it does not assume): ρ' gives the picks x -> a_x, y_i -> g_i, everyone else unchanged;
replaying ρ's upgrades is valid; y_k's upgrade with {g_k, c} is valid (variants Psi, Psi++); after envy-free upgrades
to a fixpoint (c4trace) omega' <= omega - 1 (Psi, Psi++, Psi+), or omega' <= omega with q not frozen (Psi_q).
Run on the runs that no written move of k4/one4.md §2-§4 covers (Ω, Ω_q, Ψ, Ψ_q, Ω⁺, Ψ⁺, Ψ⁺⁺, Ψᵘ), each crossed with
its first-insertion outcome (k4/one4_firstins.py: B4w or key drops).
    python3 k4/one4_psi_r.py CERTS.json.gz"""
import os, sys, re, json, gzip, collections
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, 'c4tools')); sys.path.insert(0, HERE)
import c4omega1 as O, c4trace as T
from one4_psi_u import run_auto


def check(line, x):
    sets, vals, order, blocks, picks, upg, Jpost, w = O.parse(line)
    I = T.Inst(sets, vals); n = I.n; Y = [None if y < 0 else y for y in picks]
    q = next(i for i in range(n) if len(sets[i]) == 4)
    above = lambda i: set(I.ord[i][:I.rank[i][Y[i]]]) if Y[i] is not None else set(I.R[i])
    junk = lambda g: Jpost >> g & 1
    # (Ψ1)
    if x in upg or Y[x] is None or Y[x] == I.ord[x][0]: return 'Psi1 fails'
    yx, ax = Y[x], I.ord[x][0]
    if any(yx in above(i) for i in range(n) if i != x): return 'Psi1 fails'
    holder = {Y[i]: i for i in range(n) if Y[i] is not None}
    if ax not in holder: return 'Psi2 fails: nobody holds a_x'
    NA = set().union(*[above(i) for i in range(n) if i not in upg])
    # (Ψ2)
    chain, cur = [], holder[ax]
    while True:
        if cur in chain or cur == x or cur in upg or blocks[cur] != blocks[x]: return 'Psi2 fails'
        if Y[cur] not in NA: return 'Psi2 fails: chain agent free'
        chain.append(cur)
        gone = {Y[z] for z in chain}
        g = next((h for h in I.ord[cur] if h not in gone), None)
        if g is None: return 'Psi2 fails: nothing left'
        if g == yx or junk(g): break
        if g not in holder: return 'Psi2 fails: neither pick nor junk'
        cur = holder[g]
    yk, gk = chain[-1], g
    # count hypotheses
    cands = [c for c in I.ord[yk] if c != gk and (junk(c) or c == yx) and
             I.val(yk, [gk, c]) >= I.val(yk, [h for h in I.R[yk] if h not in (gk, c)])]
    psi4 = not any(Y[yk] in above(i) for i in range(n) if i not in chain and i != x and i not in upg)
    C = any(g_ != ax and any(Y[h] == g_ and h not in chain and h not in upg and h != x for h in range(n))
            and not any(g_ in above(i) for i in range(n) if i != x and i not in upg) for g_ in above(x))
    if cands and psi4: var = 'Psi'
    elif cands and C: var = 'Psi++'
    elif C: var = 'Psi+'
    elif yk == q and not cands: var = 'Psi_q'
    else: return 'count hypotheses fail'
    # (R) and the picks
    prefix = [a for a in order if blocks[a] < blocks[x]]
    new = prefix + [x] + chain + [a for a in order if a not in prefix and a != x and a not in chain]
    Y2 = run_auto(I, new)
    if isinstance(Y2, str): return 'R fails: ' + Y2
    want = list(Y); want[x] = ax
    for i_, z in enumerate(chain): want[z] = Y[chain[i_ + 1]] if i_ + 1 < len(chain) else gk
    if Y2 != want: return 'PROOF STEP 1 FAILS: picks %s, expected %s' % (Y2, want)
    # the state
    pos = {a: k for k, a in enumerate(order)}
    st = T.State(I, [frozenset([y]) if y is not None else frozenset() for y in Y2], ['pick'] * n,
                 frozenset(range(I.m)) - {y for y in Y2 if y is not None}, [pos[i] for i in range(n)], blocks, Y2)
    for k, h in sorted(upg.items()):
        B = frozenset(g_ for g_ in range(I.m) if h >> g_ & 1); g_ = next(iter(B - {Y[k]}))
        st.base[k] = frozenset([Y2[k], g_]); st.kind[k] = 'upg'; st.J = st.J - {g_}
    if not st.valid(): return 'PROOF STEP 2 FAILS: replayed upgrades invalid'
    if var in ('Psi', 'Psi++'):
        ck = cands[0]
        st.base[yk] = frozenset([gk, ck]); st.kind[yk] = 'upg'; st.J = st.J - {ck}
        if not st.valid(): return 'PROOF STEP 2 FAILS: y_k upgrade invalid'
    w1 = st.omega(); fin = T.upgrades(st, 2); w2 = fin.omega()
    if var == 'Psi_q':
        if w1 > w or w2 > w1 or fin.frozen()[q]: return 'PROOF COUNT FAILS (Psi_q): omega %d -> %d -> %d' % (w, w1, w2)
    elif w1 > w - 1 or w2 > w1: return 'PROOF COUNT FAILS (%s): omega %d -> %d -> %d' % (var, w, w1, w2)
    return 'holds [%s]; omega %d -> %d' % (var, w, w2)


def best(line):
    n = len(json.loads(re.search(r'sets=(\S+)', line).group(1)))
    vs = [check(line, x) for x in range(n)]
    ok = [v for v in vs if v.startswith('holds')]
    if ok: return ok[0].split(';')[0]
    bad = [v for v in vs if 'FAILS' in v]
    if bad: return bad[0]
    return 'R fails' if any(v.startswith('R fails') for v in vs) else 'hypotheses fail'


def collect_job(c):
    import one4_residual as R, one4_omega_plus as P, one4_psi_u as PU
    out = []
    for cls, l in R.residual(c):
        if P.verdict(l, False).startswith('omega drops'): continue
        nn = len(json.loads(re.search(r'sets=(\S+)', l).group(1)))
        if any(PU.check(l, x).startswith('Psi-u holds') for x in range(nn)): continue
        out.append((cls, l))
    return out


def job(c):
    import one4_firstins as F
    return [(cls, best(l), F.outcome(l), l) for cls, l in collect_job(c)]


if __name__ == '__main__':
    from multiprocessing import Pool
    import c4check_run
    c4check_run.build()
    print('$ python3 k4/one4_psi_r.py', *sys.argv[1:], flush=True)
    cs = [c for c in json.load(gzip.open(sys.argv[1], 'rt'))['cores'] if sum(len(s) == 4 for s in c['sets']) == 1]
    out = []
    with Pool(4) as pool:
        for o in pool.imap_unordered(job, cs): out += o
    print('  runs left after the written moves of k4/one4.md §2-§4:', len(out))
    print('  (class, Lemma Psi-R verdict, first-insertion outcome of k4/one4_firstins.py): count')
    Tl = collections.Counter((cls, v.split(':')[0], f) for cls, v, f, _ in out)
    for k in sorted(Tl): print('   ', k, Tl[k])
    for cls, v, f, l in out:
        if 'FAILS' in v: print('FAILURE', v, l[:300])
    print('  total by verdict:', dict(collections.Counter(v.split(':')[0] for _, v, _, _ in out)))
    print('  proof-step failures:', sum('FAILS' in v for _, v, _, _ in out))
