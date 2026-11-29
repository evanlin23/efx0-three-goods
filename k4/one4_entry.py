"""Entry lemma (k4/one4.md §14): in every uncovered run (one 4-good agent q, ω >= 1, none of Theorems A₄, B₄, B₄ʷ, A₄ᵀ,
A₄⁺ applies) some agent is frozen, and every need chain from a frozen agent ends at a terminal t (free, not upgraded)
that needs a good. So t has no pick (the setting of Lemma Δ's (Δ1)), or holds a good Y_t below its top that no
non-upgraded agent ranks above its pick ((Ψ1) for x = t, or Lemma Ψᵘ's setting when only upgraded agents do).
This script checks, for every uncovered run (KCASE lines of k4/c4check.c -X -Y, as in k4/one4_coverage.py):
  F nonempty; every frozen agent has a need chain (k4/c4.md (A4)) ending at a terminal; and the kind of each end t:
  'no pick', 'below top, (Ψ1)' (no agent at all ranks Y_t above its pick), 'below top, upgraded grabbers only'.
    python3 k4/one4_entry.py CERTS.json.gz"""
import os, sys, json, gzip, collections
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, 'c4tools')); sys.path.insert(0, HERE)
import c4omega1 as O, c4trace as T
import one4_coverage as CV


def entry(l):
    sets, vals, order, blocks, picks, upg, Jpost, w = O.parse(l)
    I = T.Inst(sets, vals); n = I.n; Y = [None if y < 0 else y for y in picks]
    above = lambda i: set(I.ord[i][:I.rank[i][Y[i]]]) if Y[i] is not None else set(I.R[i])
    NA = set().union(*[above(i) for i in range(n) if i not in upg])
    F = [i for i in range(n) if i not in upg and Y[i] is not None and Y[i] in NA]
    Tm = [i for i in range(n) if i not in upg and i not in F]
    if not F: return 'F EMPTY'
    # need chains: x0 in F, x_{i+1} not upgraded needs Y_{x_i}; stop at a terminal
    ends = set()
    for x0 in F:
        seen, frontier, found = {x0}, [x0], False
        while frontier:
            z = frontier.pop()
            for u in range(n):
                if u in upg or u in seen or Y[z] not in above(u): continue
                if u in Tm: ends.add(u); found = True
                else: seen.add(u); frontier.append(u)
        if not found: return 'NO CHAIN FROM A FROZEN AGENT'
    kinds = set()
    for t in ends:
        if not above(t): return 'END NEEDS NOTHING'
        if Y[t] is None: kinds.add('no pick')
        elif not any(Y[t] in above(i) for i in range(n) if i != t): kinds.add('below top, (Psi1)')
        else: kinds.add('below top, upgraded grabbers only')
    return ' + '.join(sorted(kinds))


def job(c):
    return collections.Counter((cls, entry(l)) for cls, l in CV.runs(c) if l != 'CAP')


if __name__ == '__main__':
    from multiprocessing import Pool
    import c4check_run
    c4check_run.build()
    print('$ python3 k4/one4_entry.py', *sys.argv[1:], flush=True)
    cs = [c for c in json.load(gzip.open(sys.argv[1], 'rt'))['cores'] if sum(len(s) == 4 for s in c['sets']) == 1]
    Tl = collections.Counter()
    with Pool(4) as pool:
        for o in pool.imap_unordered(job, cs, chunksize=4): Tl.update(o)
    for k in sorted(Tl): print('   ', k, Tl[k])
    bad = sum(c for (cls, v), c in Tl.items() if v.isupper() or 'EMPTY' in v or 'NO CHAIN' in v or 'NOTHING' in v)
    print('  uncovered runs:', sum(Tl.values()), ' violations of the entry lemma:', bad)
