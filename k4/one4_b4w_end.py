"""Theorem B₄ʷ-end in count form (k4/one4.md §19).  For every uncovered run with q inserted first (k4/one4_qfirst.py), this
checks the theorem's hypotheses, in this order:
  - some need chain q = x_0 -> ... -> x_s = t to a terminal t;
  - some O ⊆ R_q ∩ (J ∪ B_t) (with --J: O ⊆ R_q ∩ J) with v_q(O) > v_q(a_q);
  - the count: the agents threatened by W_t = J ∪ B_t with their base after the rotation can all be made safe by
    keeping a set H' ⊆ J' = W_t ∖ O of goods out of q's bundle, with #H' <= S' (the slots of P').
It prints how often the count holds.  The theorem then gives a valid owner q, so no completion is searched here;
k4/one4_qfirst_repair.py is the independent brute-force cross-check (k4/one4.md §19).
    python3 k4/one4_b4w_end.py CERTS.json.gz [SAMPLE] [--J]"""
import sys, json, gzip, itertools, collections
sys.path.insert(0, 'k4/c4tools'); sys.path.insert(0, 'k4'); sys.path.insert(0, 'k3')
import c4omega1 as O, c4trace as T, k3algo as K
from one4_qfirst import runs
def threatened(I, x, L, base):
    """max over h in L of v_x(L - h) > v_x(base)"""
    vb = I.val(x, base)
    return any(I.val(x, [g for g in L if g != h]) > vb for h in L) if L else False
def count_form(l, restrict_J=False):
    sets, vals, order, blocks, picks, upg, Jpost, w = O.parse(l)
    I = T.Inst(sets, vals); n = I.n; m = I.m; Y = [None if y < 0 else y for y in picks]
    q = next(i for i in range(n) if len(sets[i]) == 4)
    above = lambda Yv, i: set(I.ord[i][:I.rank[i][Yv[i]]]) if Yv[i] is not None else set(I.R[i])
    NA = set().union(*[above(Y, i) for i in range(n) if i not in upg])
    Fz = {i for i in range(n) if i not in upg and Y[i] is not None and Y[i] in NA}
    Tm = [i for i in range(n) if i not in upg and i not in Fz]
    J = {g for g in range(m) if Jpost >> g & 1}
    ubase = {k: frozenset(g for g in range(m) if h >> g & 1) for k, h in upg.items()}
    chains = []
    def rec(p):
        z = p[-1]
        if z in Tm and len(p) > 1: chains.append(list(p)); return
        for u in range(n):
            if u in p or u in upg or Y[z] is None or Y[z] not in above(Y, u): continue
            rec(p + [u])
    rec([q])
    aq = I.ord[q][0]
    for ch in chains:
        t = ch[-1]
        Y2 = list(Y)
        for i in range(1, len(ch)): Y2[ch[i]] = Y[ch[i - 1]]
        Y2[q] = None
        Wt = J | ({Y[t]} if Y[t] is not None else set())
        U2 = set(upg) | {q}
        NA2 = set().union(*[above(Y2, i) for i in range(n) if i not in U2])
        Tm2 = [i for i in range(n) if i not in U2 and not (Y2[i] is not None and Y2[i] in NA2)]
        S2 = sum(1 if Y2[i] is not None else 2 for i in Tm2)
        cand = sorted(I.R[q] & (J if restrict_J else Wt))
        for kk in range(len(cand), 1, -1):
            for Oq in itertools.combinations(cand, kk):
                if I.val(q, Oq) <= I.val(q, [aq]): continue
                Jp = Wt - set(Oq)
                fam = []
                ok = True
                for x in range(n):
                    if x in U2: continue
                    bx = ubase.get(x, frozenset([Y2[x]]) if Y2[x] is not None else frozenset())
                    L = sorted(I.R[x] & Wt)
                    if not threatened(I, x, L, bx): continue
                    avail = [g for g in L if g in Jp]
                    # x is safe iff, after removing the kept-out goods, X_q ∩ R_x cannot threaten: keep out enough so that
                    # what remains in L is not threatening; for a 3-good x with L = {b, c} one good suffices
                    need = None
                    for kk2 in range(1, len(avail) + 1):
                        for Hs in itertools.combinations(avail, kk2):
                            if not threatened(I, x, [g for g in L if g not in Hs], bx): need = Hs; break
                        if need: break
                    if not need: ok = False; break
                    fam.append(set(g for g in avail))   # x needs one good out of these (checked 1 suffices for 3-good)
                if not ok: continue
                # minimum hitting set of fam within Jp
                goods = sorted(Jp)
                best = None
                for kk3 in range(0, len(goods) + 1):
                    for Hs in itertools.combinations(goods, kk3):
                        if all(set(Hs) & f for f in fam): best = kk3; break
                    if best is not None: break
                if best is not None and best <= S2: return 'count holds'
    return 'count fails'
if __name__ == '__main__':
    import c4check_run; c4check_run.build()
    print('$ python3 k4/one4_b4w_end.py', *sys.argv[1:], flush=True)
    f = sys.argv[1]; rj = '--J' in sys.argv
    cs = [c for c in json.load(gzip.open(f, 'rt'))['cores'] if sum(len(s) == 4 for s in c['sets']) == 1]
    if len([a for a in sys.argv if a.isdigit()]):
        import random; random.seed(5); cs = random.sample(cs, int([a for a in sys.argv if a.isdigit()][0]))
    from multiprocessing import Pool
    def job(c): return collections.Counter(count_form(l, rj) for cls, l in runs(c, ['-Q']))
    Tl = collections.Counter()
    with Pool(4) as p:
        for o in p.imap_unordered(job, cs): Tl.update(o)
    print(dict(Tl))
