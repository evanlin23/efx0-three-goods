"""The single repair for uncovered q-first runs (k4/one4.md §18; EVIDENCE, brute force).  For each uncovered run with q
inserted first (k4/one4_qfirst.py; class "q frozen, no chain to r"), try
  rotate q: along a need chain q = x_0 -> ... -> x_s = t to a terminal t, each x_i takes Y_{x_{i-1}}, q takes a base
            O ⊆ R_q ∩ (J ∪ {Y_t}) with |O| >= 2 (largest first), q is the owner;
  owner t / owner other terminal: the current state with that terminal as owner;
and records which give an EFX₀ completion (every placement of the free goods into slots and the owner's bundle,
checked by k3algo.raw_efx0).
    python3 k4/one4_qfirst_repair.py CERTS.json.gz [SAMPLE]"""
import os, sys, json, gzip, itertools, collections
sys.path.insert(0, 'k4/c4tools'); sys.path.insert(0, 'k4'); sys.path.insert(0, 'k3')
import c4omega1 as O, c4trace as T, k3algo as K
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from one4_qfirst import runs
def completions(n, m, v, base, owner, slots):
    """try every placement of the free goods into slots (one each) and the owner's bundle"""
    held = set().union(*base)
    J = [g for g in range(m) if g not in held]
    for lab in itertools.product(range(len(slots) + 1), repeat=len(J)):
        if any(c > 1 for c in collections.Counter(l for l in lab if l < len(slots)).values()): continue
        X = [None] * m
        for i in range(n):
            for g in base[i]: X[g] = i
        for g, l in zip(J, lab): X[g] = slots[l] if l < len(slots) else owner
        if K.raw_efx0(n, m, v, X): return True
    return False
def analyse(l):
    sets, vals, order, blocks, picks, upg, Jpost, w = O.parse(l)
    I = T.Inst(sets, vals); n = I.n; m = I.m; Y = [None if y < 0 else y for y in picks]
    v = [dict(zip(s, x)) for s, x in zip(sets, vals)]
    q = next(i for i in range(n) if len(sets[i]) == 4)
    above = lambda i: set(I.ord[i][:I.rank[i][Y[i]]]) if Y[i] is not None else set(I.R[i])
    NA = set().union(*[above(i) for i in range(n) if i not in upg])
    Fz = {i for i in range(n) if i not in upg and Y[i] is not None and Y[i] in NA}
    Tm = [i for i in range(n) if i not in upg and i not in Fz]
    J = {g for g in range(m) if Jpost >> g & 1}
    ubase = {k: frozenset(g for g in range(m) if h >> g & 1) for k, h in upg.items()}
    def base_of(i): return ubase.get(i, frozenset([Y[i]]) if Y[i] is not None else frozenset())
    # need chains from q to terminals
    chains = []
    def rec(p):
        z = p[-1]
        if z in Tm and len(p) > 1: chains.append(list(p)); return
        for u in range(n):
            if u in p or u in upg or Y[z] is None or Y[z] not in above(u): continue
            rec(p + [u])
    rec([q])
    res = set()
    for ch in chains:
        t = ch[-1]
        Wt = J | ({Y[t]} if Y[t] is not None else set())
        avail = sorted(I.R[q] & Wt)
        for kk in range(len(avail), 1, -1):
            hit = False
            for Oq in itertools.combinations(avail, kk):
                base = [base_of(i) for i in range(n)]
                for i in range(1, len(ch)): base[ch[i]] = frozenset([Y[ch[i - 1]]])
                base[q] = frozenset(Oq)
                slots = [i for i in range(n) if i != q and i not in upg and len(base[i]) <= 1]
                if completions(n, m, v, base, q, slots):
                    res.add('rotate q to t, O = all' if kk == len(avail) else 'rotate q to t, O a proper subset'); hit = True; break
            if hit: break
    for t in Tm:
        base = [base_of(i) for i in range(n)]
        slots = [i for i in range(n) if i != t and i not in upg and len(base[i]) <= 1 and i not in Fz]
        if completions(n, m, v, base, t, slots): res.add('owner t' if any(ch[-1] == t for ch in chains) else 'owner other terminal')
    return tuple(sorted(res)) or ('NONE',)
if __name__ == '__main__':
    import c4check_run; c4check_run.build()
    print('$ python3 k4/one4_qfirst_repair.py', *sys.argv[1:], flush=True)
    f = sys.argv[1]
    cs = [c for c in json.load(gzip.open(f, 'rt'))['cores'] if sum(len(s) == 4 for s in c['sets']) == 1]
    if len(sys.argv) > 2:
        import random; random.seed(5); cs = random.sample(cs, int(sys.argv[2]))
    from multiprocessing import Pool
    def job(c): return collections.Counter(analyse(l) for cls, l in runs(c, ['-Q']))
    Tl = collections.Counter()
    with Pool(4) as p:
        for o in p.imap_unordered(job, cs): Tl.update(o)
    for k, c in sorted(Tl.items(), key=lambda t: -t[1]): print(c, k)

def smallest_none(f):
    import c4check_run; c4check_run.build()
    cs = sorted([c for c in json.load(gzip.open(f, 'rt'))['cores'] if sum(len(s) == 4 for s in c['sets']) == 1], key=lambda c: c['m'])
    for c in cs:
        for cls, l in runs(c, ['-Q']):
            if analyse(l) == ('NONE',): return l
