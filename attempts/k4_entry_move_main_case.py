"""Main case of the entry move (attempts/k4-entry-move-R-only.md): r needs a good; insert r at the start of the last block,
then P-steps first in ρ's order.  Tallies whether (R) (ρ's relative order) is legal, the numbers of falling and rising agents,
released minus new needed goods before upgrades, and whether the key drops.  python3 attempts/k4_entry_move_main_case.py CERTS"""
import sys, json, gzip, collections
sys.path.insert(0, 'k4/c4tools'); sys.path.insert(0, 'k4'); sys.path.insert(0, 'k3')
import c4omega1 as O, c4trace as T, one4_coverage as CV, one4_firstins as F
from one4_entry_move import rerun
from one4_psi_u import run_auto
def job(c):
    out = collections.Counter()
    for cls, l in CV.runs(c):
        if l == 'CAP': continue
        sets, vals, order, blocks, picks, upg, Jpost, w = O.parse(l)
        I = T.Inst(sets, vals); n = I.n; Y = [None if y < 0 else y for y in picks]
        q = next(i for i in range(n) if len(sets[i]) == 4)
        above = lambda Yv, i: set(I.ord[i][:I.rank[i][Yv[i]]]) if Yv[i] is not None else set(I.R[i])
        NA = set().union(*[above(Y, i) for i in range(n) if i not in upg])
        Fz = {i for i in range(n) if i not in upg and Y[i] is not None and Y[i] in NA}
        r = max((i for i in range(n) if i not in upg), key=order.index)
        if r in Fz or not above(Y, r): continue          # main case: r needy
        prefix = [a for a in order if blocks[a] < blocks[r]]
        rest = [a for a in order if a not in prefix and a != r]
        YR = run_auto(I, prefix + [r] + rest)
        Rok = not isinstance(YR, str)
        Y2, seq, lead = rerun(I, prefix + [r], rest)
        ch = [a for a in range(n) if Y2[a] != Y[a]]
        fall = [a for a in ch if a != r and (Y2[a] is None or (Y[a] is not None and I.rank[a][Y2[a]] > I.rank[a][Y[a]]))]
        rise = [a for a in ch if a != r and a not in fall]
        # NA after Phase 1 (no upgrades), with rho's upgraded agents still excluded if they keep their pick
        keep_upg = {u for u in upg if Y2[u] == Y[u]}
        NA2 = set().union(*[above(Y2, i) for i in range(n) if i not in keep_upg])
        released = NA - NA2; new = NA2 - NA
        leaders0 = {a for a in prefix if a == next(b for b in order if blocks[b] == blocks[a])}
        st = F.state(I, Y2, seq, leaders0 | lead | {r})
        k0 = (w, 1 if q in Fz else 0, -order.index(q)); k1 = (st.omega(), 1 if st.frozen()[q] else 0, -seq.index(q))
        out[(('R holds' if Rok else 'R fails'), 'falls %d rises %d' % (len(fall), len(rise)), 'upg among changed %d' % len(set(ch) & set(upg)),
             'rel-new (no upg) %+d' % (len(released) - len(new)), 'key drops' if k1 < k0 else 'NO DROP')] += 1
    return out
if __name__ == '__main__':
    import c4check_run; c4check_run.build()
    from multiprocessing import Pool
    cs = [c for c in json.load(gzip.open(sys.argv[1], 'rt'))['cores'] if sum(len(s) == 4 for s in c['sets']) == 1]
    Tl = collections.Counter()
    with Pool(2) as p:
        for o in p.imap_unordered(job, cs): Tl.update(o)
    for k, c in sorted(Tl.items(), key=lambda t: -t[1])[:30]: print(c, k)
    print('total', sum(Tl.values()))
