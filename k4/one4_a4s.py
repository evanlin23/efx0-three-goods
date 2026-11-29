"""Theorem A₄ˢ(o) (k4/one4.md §28): Theorem A₄⁺(o) with one joint kept-out set.  For each uncovered q-first run (KCASE
lines of k4/one4_qfirst.py) and each owner o allowed by A₄⁺(o) (not frozen with |B_o| <= 1, or upgraded), compute
  E_o   the agents x ≠ o, x ∉ U, threatened by W_o = B_o ∪ J with their base;
  E^f   those that are free, hold a pick, and have at most one good of R_x in B_o (dem = 1, own slot, Lemma 2₄);
  E^c   the rest;
  dem⁺  = |E^f| + Σ_{x ∈ E^c} ρ_o(x)           (Theorem A₄⁺(o)'s demand);
  demˢ  = min over F' ⊆ E^f of |F'| + min{|D| : D ⊆ J, no x ∈ E ∖ F' threatened by W_o ∖ D with its base}
          (Theorem A₄ˢ(o)'s demand: the agents of F' protect themselves with their own slot, D protects the rest);
  room  = S - cap(o).
Theorem A₄ˢ(o): demˢ <= room makes o valid.  The script CHECKS every owner it certifies by building the completion of
the proof (the slots of F' first, each with its best junk good, then D, then any junk) and running k3algo.raw_efx0.  It tallies
the deficits dem - room for o = r and the runs covered, against the classes of §25.
    python3 k4/one4_a4s.py CERTS.json.gz"""
import os, sys, json, gzip, itertools, collections
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, 'c4tools')); sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'k3'))
import k3algo as K
import one4_other_rot as OR, one4_b4w_end as B, one4_shared as SH
from one4_b4w_end import threatened
from one4_qfirst import runs

INF = 99


def owner_a4(l, o, st):
    sets, vals, order, blocks, I, v, Y, upg, base, J, w, nd, fz, cap, S = st
    n, m = I.n, I.m
    Wo = sorted(set(J) | set(base[o]))
    Jl = sorted(J)
    E = [x for x in range(n) if x != o and x not in upg and threatened(I, x, Wo, sorted(base[x]))]
    Ef = [x for x in E if x not in fz and Y[x] is not None and len(I.R[x] & set(base[o])) <= 1]
    Ec = [x for x in E if x not in Ef]
    def rho(x):
        Rj = sorted(I.R[x] & set(J))
        for c_ in range(len(Rj) + 1):
            for D in itertools.combinations(Rj, c_):
                if not threatened(I, x, sorted(set(Wo) - set(D)), sorted(base[x])): return c_
        return INF
    demp = len(Ef) + sum(rho(x) for x in Ec)
    # demˢ: the least |F'| + |D| over F' ⊆ E^f (agents protected by their own slot) and D ⊆ J protecting E ∖ F'
    dems, Dbest, Fself = INF, None, None
    for kf in range(len(Ef) + 1):
        for Fp in itertools.combinations(Ef, kf):
            rest = [x for x in E if x not in Fp]
            for c_ in range(len(Jl) + 1):
                if kf + c_ >= dems: break
                hit = next((D for D in itertools.combinations(Jl, c_)
                            if not any(threatened(I, x, sorted(set(Wo) - set(D)), sorted(base[x])) for x in rest)), None)
                if hit is not None:
                    dems, Dbest, Fself = kf + c_, hit, list(Fp); break
    room = S - cap[o]
    ok = None
    if dems <= room:
        # the completion of the proof
        X = [None] * m
        for i in range(n):
            for g in base[i]: X[g] = i
        left = {i: cap[i] for i in range(n) if i != o}
        for x in Fself:
            g = next((g for g in I.ord[x] if g in J and X[g] is None), None)
            if g is None: g = next(g for g in Jl if X[g] is None)
            X[g] = x; left[x] -= 1
        for g in Dbest:
            if X[g] is None:
                y = next(i for i in left if left[i] > 0); X[g] = y; left[y] -= 1
        for g in Jl:
            if X[g] is None and any(left[i] > 0 for i in left):
                y = next(i for i in left if left[i] > 0); X[g] = y; left[y] -= 1
        for g in Jl:
            if X[g] is None: X[g] = o
        ok = K.raw_efx0(n, m, v_of(sets, vals), X)
    return demp - room, dems - room, ok, len(E), len(Ef)


def v_of(sets, vals): return [dict(zip(s, x)) for s, x in zip(sets, vals)]


def analyse(l):
    sets, vals, order, blocks, I, v, Y, upg, base, J, w = OR.state(l)
    n = I.n
    nd = [OR.needs(I, v, i, base[i], i in upg) for i in range(n)]
    NA = set().union(*nd)
    fz = {i for i in range(n) if len(base[i]) == 1 and next(iter(base[i])) in NA}
    cap = {i: (0 if i in fz else max(0, 2 - len(base[i]))) for i in range(n)}
    S = sum(cap.values())
    st = (sets, vals, order, blocks, I, v, Y, upg, base, J, w, nd, fz, cap, S)
    r = max((i for i in range(n) if i not in upg), key=lambda i: order.index(i))
    res = {}
    for o in range(n):
        if o in fz or (o not in upg and len(base[o]) > 1): continue
        res[o] = owner_a4(l, o, st)
    return r, res


def job(c):
    out = collections.Counter(); fails = []
    for cls, l in runs(c, ['-Q']):
        cl = 'B4w-end (b\')' if B.count_form(l) == 'count holds' else ('F2' if SH.oexists(l) else 'F1')
        r, res = analyse(l)
        dp, ds, ok, ne, nf = res[r]
        anyo = any(x[1] <= 0 for x in res.values())
        out[(cl, 'deficit A4+(r) %d' % min(dp, 9), 'A4s(r) %d' % min(ds, 9), 'some owner by A4s' if anyo else 'no owner by A4s')] += 1
        for o, x in res.items():
            if x[2] is False: fails.append((o, l))
    return out, fails


if __name__ == '__main__':
    from multiprocessing import Pool
    import c4check_run
    c4check_run.build()
    print('$ python3 k4/one4_a4s.py', *sys.argv[1:], flush=True)
    cs = [c for c in json.load(gzip.open(sys.argv[1], 'rt'))['cores'] if sum(len(s) == 4 for s in c['sets']) == 1]
    T = collections.Counter(); F = []
    with Pool(4) as pool:
        for o, f in pool.imap_unordered(job, cs): T.update(o); F += f
    print('  uncovered q-first runs:', sum(T.values()))
    print('  (class of §25, deficit of A4+(r) = dem+ - room, deficit of A4s(r) = dems - room (9 = none/infinite), some owner by A4s): runs')
    for k_, c_ in sorted(T.items()): print('   ', k_, c_)
    print('  runs with owner r certified by A4s(r):', sum(c_ for k_, c_ in T.items() if int(k_[2].split()[1]) <= 0))
    print('  runs with owner r certified by A4+(r):', sum(c_ for k_, c_ in T.items() if int(k_[1].split()[-1]) <= 0))
    print('  proof failures (certified owner, completion not EFX0):', len(F))
    for o, l in F[:5]: print('  FAIL owner', o, l[:300])
