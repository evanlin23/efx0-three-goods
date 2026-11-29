"""Structural conditions (s1)-(s3) of the count lemma for Theorem B₄ʷ-end (k4/one4.md §20), on every uncovered q-first run:
some need chain q -> ... -> t and some O ⊆ R_q ∩ J with v_q(O) > a_q such that (s1) the last good of the chain is needed
in P by no agent other than t, (s2) no exposed leader in the (β) class has {b_x, c_x} ⊆ O, (s3) no conflict at r.
Prints the best (s1, s2, s3) per run, or why no (chain, O) exists.
    python3 k4/one4_b4w_end_s123.py CERTS.json.gz [SAMPLE]"""
import sys, json, gzip, itertools, collections
sys.path.insert(0, 'k4/c4tools'); sys.path.insert(0, 'k4'); sys.path.insert(0, 'k3')
import c4omega1 as O, c4trace as T
from one4_qfirst import runs
from one4_b4w_end import threatened
def analyse(l):
    sets, vals, order, blocks, picks, upg, Jpost, w = O.parse(l)
    I = T.Inst(sets, vals); n = I.n; m = I.m; Y = [None if y < 0 else y for y in picks]
    q = next(i for i in range(n) if len(sets[i]) == 4)
    above = lambda Yv, i: set(I.ord[i][:I.rank[i][Yv[i]]]) if Yv[i] is not None else set(I.R[i])
    NA = set().union(*[above(Y, i) for i in range(n) if i not in upg])
    Fz = {i for i in range(n) if i not in upg and Y[i] is not None and Y[i] in NA}
    Tm = [i for i in range(n) if i not in upg and i not in Fz]
    J = {g for g in range(m) if Jpost >> g & 1}
    r = max((i for i in range(n) if i not in upg), key=order.index)
    W = J | ({Y[r]} if Y[r] is not None else set())
    base = lambda i: frozenset([Y[i]]) if Y[i] is not None else frozenset()
    Er = [x for x in range(n) if x not in upg and x != r and x != q and threatened(I, x, sorted(I.R[x] & W), base(x))]
    def ends(x):   # terminal ends of need chains from x (x itself if terminal)
        if x in Tm: return {x}
        out, seen, fr = set(), {x}, [x]
        while fr:
            z = fr.pop()
            for u in range(n):
                if u in upg or u in seen or Y[z] is None or Y[z] not in above(Y, u): continue
                if u in Tm: out.add(u)
                else: seen.add(u); fr.append(u)
        return out
    chains = []
    def rec(p):
        z = p[-1]
        if z in Tm and len(p) > 1: chains.append(list(p)); return
        for u in range(n):
            if u in p or u in upg or Y[z] is None or Y[z] not in above(Y, u): continue
            rec(p + [u])
    rec([q])
    aq = I.ord[q][0]
    flags = collections.Counter()
    best = None
    for ch in chains:
        t = ch[-1]
        g_last = Y[ch[-2]]
        s1 = not any(g_last in above(Y, i) for i in range(n) if i not in upg and i != t)
        Wt = J | ({Y[t]} if Y[t] is not None else set())
        r_exp = r != t and threatened(I, r, sorted(I.R[r] & Wt), base(r))
        for kk in (3, 2):
            for Oq in itertools.combinations(sorted(I.R[q] & J), kk):
                if I.val(q, Oq) <= I.val(q, [aq]): continue
                Os = set(Oq)
                beta = [x for x in Er if Y[t] not in I.R[x]] + ([r] if r_exp and Y[t] not in I.R[r] else [])
                s2 = not any(set(I.ord[x][1:3]) <= Os for x in beta)
                s3 = not (r_exp and Y[t] not in I.R[r] and any(ends(x) == {r} and not (set(I.ord[x][1:3]) & set(I.ord[r][1:3]) & (J - Os)) for x in Er if Y[t] not in I.R[x]))
                key = (s1, s2, s3)
                if best is None or sum(key) > sum(best): best = key
    if not chains: return 'no chain'
    if best is None: return 'no O in J worth more than a_q'
    return 's1 %s s2 %s s3 %s' % best
if __name__ == '__main__':
    import c4check_run; c4check_run.build()
    print('$ python3 k4/one4_b4w_end_s123.py', *sys.argv[1:], flush=True)
    f = sys.argv[1]
    cs = [c for c in json.load(gzip.open(f, 'rt'))['cores'] if sum(len(s) == 4 for s in c['sets']) == 1]
    if len(sys.argv) > 2:
        import random; random.seed(5); cs = random.sample(cs, int(sys.argv[2]))
    from multiprocessing import Pool
    def job(c): return collections.Counter(analyse(l) for cls, l in runs(c, ['-Q']))
    Tl = collections.Counter()
    with Pool(4) as p:
        for o in p.imap_unordered(job, cs): Tl.update(o)
    for k, v in sorted(Tl.items(), key=lambda t: -t[1]): print(v, k)
