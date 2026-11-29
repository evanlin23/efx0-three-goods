import sys, json, gzip, collections
sys.path.insert(0, 'k4/c4tools'); sys.path.insert(0, 'k4'); sys.path.insert(0, 'k3')
import c4omega1 as O, c4trace as T, one4_coverage as CV, one4_firstins as F
from one4_entry_move import rerun
def job(c):
    out = collections.Counter()
    for cls, l in CV.runs(c):
        if l == 'CAP': continue
        sets, vals, order, blocks, picks, upg, Jpost, w = O.parse(l)
        I = T.Inst(sets, vals); n = I.n; Y = [None if y < 0 else y for y in picks]
        above = lambda Yv, i: set(I.ord[i][:I.rank[i][Yv[i]]]) if Yv[i] is not None else set(I.R[i])
        NA = set().union(*[above(Y, i) for i in range(n) if i not in upg])
        Fz = {i for i in range(n) if i not in upg and Y[i] is not None and Y[i] in NA}
        r = max((i for i in range(n) if i not in upg), key=order.index)
        if r in Fz or not above(Y, r): continue
        prefix = [a for a in order if blocks[a] < blocks[r]]
        Y2, seq, lead = rerun(I, prefix + [r], [a for a in order if a not in prefix and a != r])
        holder = {Y[i]: i for i in range(n) if Y[i] is not None}
        desc = []
        for a in range(n):
            if a == r or Y2[a] == Y[a]: continue
            up = Y[a] is None or (Y2[a] is not None and I.rank[a][Y2[a]] < I.rank[a][Y[a]])
            g = Y2[a]
            src = 'nothing' if g is None else ('junk' if Jpost >> g & 1 else ('Y_r' if g == Y[r] else ('pick of faller' if holder.get(g) is not None and Y2[holder[g]] != Y[holder[g]] else 'upg good' if holder.get(g) is None else 'pick of ' + ('r' if holder[g] == r else 'other'))))
            desc.append(('rise' if up else 'fall') + '->' + src + ('(top)' if g is not None and g == I.ord[a][0] else '') + ('[upg]' if a in upg else '') + ('[was frozen]' if a in Fz else '[was free]'))
        out[tuple(sorted(desc))] += 1
    return out
if __name__ == '__main__':
    import c4check_run; c4check_run.build()
    from multiprocessing import Pool
    cs = [c for c in json.load(gzip.open(sys.argv[1], 'rt'))['cores'] if sum(len(s) == 4 for s in c['sets']) == 1]
    Tl = collections.Counter()
    with Pool(2) as p:
        for o in p.imap_unordered(job, cs): Tl.update(o)
    for k, c in sorted(Tl.items(), key=lambda t: -t[1])[:20]: print(c, k)
