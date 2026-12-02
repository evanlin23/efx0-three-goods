"""Dead ends for EFX0 and for weak EFX in the instances of results/k4_ls4_failures_4_pure.tsv (and K4.LS.DEAD).

For each instance, every junk-free partial allocation Y (each good to an agent that values it, or to the pool) that is
EFX0 (resp. weak EFX) among its bundles is a *dead end* if no complete EFX0 (resp. weak-EFX) allocation X has
v_i(X_i) >= v_i(Y_i) for every agent i. The script counts dead ends of each kind. Exact integer arithmetic.
    python3 k4/weak_efx_all_deadends.py [MAX_M]"""
import itertools, sys
sys.path.insert(0, 'k4')
from weak_efx_deadends import parse, bundles, is_efx

def pareto(vecs):
    vecs = sorted(set(vecs), reverse=True)
    out = []
    for x in vecs:
        if not any(all(a >= b for a, b in zip(y, x)) for y in out): out.append(x)
    return out

def run(n, m, v):
    comp = {False: [], True: []}
    for X in itertools.product(range(n), repeat=m):
        B = bundles(n, m, X); val = tuple(sum(v[i][g] for g in B[i]) for i in range(n))
        for weak in (False, True):
            if is_efx(n, v, B, weak): comp[weak].append(val)
    front = {w: pareto(comp[w]) for w in comp}
    opts = [[None] + [i for i in range(n) if v[i][g] > 0] for g in range(m)]   # junk-free: valuers or pool
    dead = {False: 0, True: 0}; part = {False: 0, True: 0}
    for Y in itertools.product(*opts):
        B = [[] for _ in range(n)]
        for g, i in enumerate(Y):
            if i is not None: B[i].append(g)
        val = tuple(sum(v[i][g] for g in B[i]) for i in range(n))
        for weak in (False, True):
            if is_efx(n, v, B, weak):
                part[weak] += 1
                if not any(all(a >= b for a, b in zip(x, val)) for x in front[weak]): dead[weak] += 1
    return part, dead

def main():
    maxm = int(sys.argv[1]) if len(sys.argv) > 1 else 9
    lines = [l for l in open('results/k4_ls4_failures_4_pure.tsv') if l[0].isdigit()]
    seen = set(); tot = {False: 0, True: 0}
    for k, l in enumerate(lines):
        n, m, v, Ym, U = parse(l)
        key = (m, tuple(map(tuple, v)))
        if key in seen or m > maxm: continue
        seen.add(key)
        part, dead = run(n, m, v)
        tot[False] += dead[False]; tot[True] += dead[True]
        print(f"tsv{k + 1}: n={n} m={m} | junk-free partial EFX0 allocations {part[False]}, dead ends {dead[False]} | "
              f"junk-free partial weak-EFX allocations {part[True]}, dead ends {dead[True]}")
    print(f"{len(seen)} distinct instances; total dead ends: EFX0 {tot[False]}, weak EFX {tot[True]}")

if __name__ == '__main__':
    main()
