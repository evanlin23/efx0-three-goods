"""The two-junk fallback for Theorem B₄ʷ-end (k4/one4.md §21): on every uncovered q-first run, whether (s1)-(s3) hold
(k4/one4_b4w_end_s123.py) and whether the fallback holds: some need chain q -> t and some O ⊆ R_q ∩ J with #O = 2 and
v_q(O) > a_q such that #J′ <= S′ after the rotation (that is, ω′ <= 0).
    python3 k4/one4_b4w_end_fallback.py CERTS.json.gz [SAMPLE]"""
import sys, json, gzip, itertools, collections
sys.path.insert(0, 'k4/c4tools'); sys.path.insert(0, 'k4'); sys.path.insert(0, 'k3')
import c4omega1 as O, c4trace as T
from one4_qfirst import runs
import one4_b4w_end_s123 as S
def analyse(l):
    v = S.analyse(l)
    sets, vals, order, blocks, picks, upg, Jpost, w = O.parse(l)
    I = T.Inst(sets, vals); n = I.n; m = I.m; Y = [None if y < 0 else y for y in picks]
    q = next(i for i in range(n) if len(sets[i]) == 4)
    above = lambda Yv, i: set(I.ord[i][:I.rank[i][Yv[i]]]) if Yv[i] is not None else set(I.R[i])
    NA = set().union(*[above(Y, i) for i in range(n) if i not in upg])
    Fz = {i for i in range(n) if i not in upg and Y[i] is not None and Y[i] in NA}
    Tm = {i for i in range(n) if i not in upg and i not in Fz}
    J = {g for g in range(m) if Jpost >> g & 1}
    aq = I.ord[q][0]
    chains = []
    def rec(p):
        z = p[-1]
        if z in Tm and len(p) > 1: chains.append(list(p)); return
        for u in range(n):
            if u in p or u in upg or Y[z] is None or Y[z] not in above(Y, u): continue
            rec(p + [u])
    rec([q])
    fb = False
    for ch in chains:
        t = ch[-1]
        Y2 = list(Y)
        for i in range(1, len(ch)): Y2[ch[i]] = Y[ch[i - 1]]
        Y2[q] = None
        U2 = set(upg) | {q}
        NA2 = set().union(*[above(Y2, i) for i in range(n) if i not in U2])
        S2 = sum(1 if Y2[i] is not None else 2 for i in range(n) if i not in U2 and not (Y2[i] is not None and Y2[i] in NA2))
        Wt = J | ({Y[t]} if Y[t] is not None else set())
        for o in itertools.combinations(sorted(I.R[q] & J), 2):
            if I.val(q, o) > I.val(q, [aq]) and len(Wt) - 2 <= S2: fb = True
    return (v, 'fallback (|O| = 2, J′ fits) holds' if fb else 'fallback fails')
if __name__ == '__main__':
    import c4check_run; c4check_run.build()
    print('$ python3 k4/one4_b4w_end_fallback.py', *sys.argv[1:], flush=True)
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
