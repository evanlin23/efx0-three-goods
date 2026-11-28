"""Changing the first insertion step (k4/one4.md §6): for every uncovered run left after Ω, Ω_q, Ψ, Ψ_q, Ω⁺, Ψ⁺, Ψᵘ
(k4/one4_residual.py, k4/one4_omega_plus.py, k4/one4_psi_u.py), try every agent z as the first inserted agent, then
Phase 1 as in k4/one4_reroot.phase1 (P-steps before insertions, smallest index).  This is a τ' of Lemma X (one changed
insertion step, then index order).  Outcome per run, best over z:
  'B4w'        Theorem B4w's hypotheses hold for q in the new state (k4/one4_reroot.b4w) and the rotated completion is EFX0;
  'key drops'  the new state has smaller omega, or equal omega with q not frozen (key(τ) = (ω, q frozen, −pos(q)));
  'owner'      (EVIDENCE) the new state has an EFX0 completion with some non-frozen owner (brute force);
  'none'.
    python3 k4/one4_firstins.py FILE"""
import os, sys, re, json, gzip, itertools, collections
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, 'c4tools')); sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'k3'))
import c4omega1 as O, c4trace as T, k3algo as K
import one4_residual as R, one4_omega_plus as P, one4_psi_u as PU, one4_reroot as RR


def state(I, Y, order, lead):
    n = I.n; blocks, b = [], -1
    for a in order:
        if a in lead: b += 1
        blocks.append(b)
    blk = {a: bb for a, bb in zip(order, blocks)}
    st = T.State(I, [frozenset([y]) if y is not None else frozenset() for y in Y], ['pick'] * n,
                 frozenset(range(I.m)) - {y for y in Y if y is not None}, [order.index(i) for i in range(n)],
                 [blk[i] for i in range(n)], Y)
    return T.upgrades(st, 2)


def owner_completion(I, v, st, o):
    n, m = I.n, I.m
    fz = st.frozen()
    held = set().union(*[set(st.base[i]) for i in range(n)])
    J = [g for g in range(m) if g not in held]
    slots = [i for i in range(n) if i != o and not fz[i] and st.kind[i] != 'upg' and len(st.base[i]) <= 1]
    for lab in itertools.product(range(len(slots) + 1), repeat=len(J)):
        if any(c > 1 for c in collections.Counter(l for l in lab if l < len(slots)).values()): continue
        X = [None] * m
        for i in range(n):
            for g in st.base[i]: X[g] = i
        for g, l in zip(J, lab): X[g] = slots[l] if l < len(slots) else o
        if K.raw_efx0(n, m, v, X): return True
    return False


def outcome(l):
    sets, vals, order, blocks, picks, upg, Jpost, w = O.parse(l)
    I = T.Inst(sets, vals); n = I.n; v = [dict(zip(s, x)) for s, x in zip(sets, vals)]
    q = next(i for i in range(n) if len(sets[i]) == 4)
    best = 'none'
    rank = {'none': 0, 'owner': 1, 'key drops': 2, 'B4w': 3}
    for z in range(n):
        Y2, ordr, lead = RR.phase1(I, z)
        res = RR.b4w(I, Y2, ordr, lead, q)
        if not isinstance(res, str):
            _, chain, Oq = res
            if RR.completion_ok(I, v, Y2, chain, Oq, q): return 'B4w'
        st = state(I, Y2, ordr, lead)
        w2 = st.omega(); qf = st.frozen()[q]
        if w2 < w or (w2 == w and not qf):
            best = max(best, 'key drops', key=rank.get); continue
        if rank[best] < 1 and any(owner_completion(I, v, st, o) for o in range(n) if not st.frozen()[o]):
            best = 'owner'
    return best


def job(c):
    out = collections.Counter()
    for cls, l in R.residual(c):
        if P.verdict(l, False).startswith('omega drops'): continue
        nn = len(json.loads(re.search(r'sets=(\S+)', l).group(1)))
        if any(PU.check(l, x).startswith('Psi-u holds') for x in range(nn)): continue
        out[(cls, outcome(l))] += 1
    return out


if __name__ == '__main__':
    import c4check_run
    c4check_run.build()
    print('$ python3 k4/one4_firstins.py', *sys.argv[1:], flush=True)
    cs = [c for c in json.load(gzip.open(sys.argv[1], 'rt'))['cores'] if sum(len(s) == 4 for s in c['sets']) == 1]
    Tl = collections.Counter()
    from multiprocessing import Pool
    with Pool(4) as pool:
        for o in pool.imap_unordered(job, cs): Tl.update(o)
    for k in sorted(Tl): print(' ', k, Tl[k])
    print('  total by outcome:', dict(collections.Counter({k[1]: 0 for k in Tl}) + sum((collections.Counter({k[1]: c}) for k, c in Tl.items()), collections.Counter())))
