"""Are the k = 4 dead ends of LS4 (ledger K4.LS.DEAD; the 19 logged failures in results/k4_ls4_failures_4_pure.tsv)
also dead ends for weak EFX?

A dead end Y (a junk-free EFX0 partial allocation) is a state that no complete EFX0 allocation weakly dominates: no
complete EFX0 allocation X has v_i(X_i) >= v_i(Y_i) for every agent i. Weak EFX (Caragiannis et al.) only lets agent i
remove goods g with v_i(g) > 0. For each logged state this script counts, over all n^m complete allocations, the EFX0
allocations and the weak-EFX allocations that weakly dominate Y, and also all EFX0 / weak-EFX complete allocations.
Exact integer arithmetic, raw definitions.
    python3 k4/weak_efx_deadends.py"""
import itertools, re, sys

def parse(line):
    m, prof, Y, U = line.rstrip('\n').split('\t')[:4]
    m = int(m)
    agents = re.findall(r'\[([^\]]*)\]', prof)
    n = len(agents)
    v = [[0] * m for _ in range(n)]
    for i, a in enumerate(agents):
        for tok in a.split():
            g, x = tok.split(':'); v[i][int(g)] = int(x)
    Ym = [int(h, 16) for h in Y.split()]
    return n, m, v, Ym, int(U, 16)

def bundles(n, m, X):
    B = [[] for _ in range(n)]
    for g, i in enumerate(X): B[i].append(g)
    return B

def is_efx(n, v, B, weak):
    for i in range(n):
        vi = sum(v[i][g] for g in B[i])
        for j in range(n):
            if i == j: continue
            tot = sum(v[i][g] for g in B[j])
            for h in B[j]:
                if weak and v[i][h] == 0: continue
                if tot - v[i][h] > vi: return False
    return True

def check(n, m, v, Ym):
    base = [sum(v[i][g] for g in range(m) if Ym[i] >> g & 1) for i in range(n)]
    c = dict(efx0=0, weak=0, efx0_dom=0, weak_dom=0)
    for X in itertools.product(range(n), repeat=m):
        B = bundles(n, m, X)
        dom = all(sum(v[i][g] for g in B[i]) >= base[i] for i in range(n))
        e0 = is_efx(n, v, B, False); w = is_efx(n, v, B, True)
        c['efx0'] += e0; c['weak'] += w
        c['efx0_dom'] += e0 and dom; c['weak_dom'] += w and dom
    return base, c

def main():
    lines = [l for l in open('results/k4_ls4_failures_4_pure.tsv') if l[0].isdigit()]
    main_dead = "7\t[0:8 2:10 5:6 6:3] [0:5 3:2 4:4 6:8] [1:1 2:8 4:6 6:4] [1:2 3:3 5:6 6:10]\t4 40 12 28\t1\n"
    rows = [('K4.LS.DEAD', main_dead)] + [(f'tsv{k + 1}', l) for k, l in enumerate(lines)]
    escaped = 0
    for name, l in rows:
        n, m, v, Ym, U = parse(l)
        base, c = check(n, m, v, Ym)
        esc = c['weak_dom'] > 0
        escaped += esc
        print(f"{name}: n={n} m={m} values-at-Y={base} | complete EFX0={c['efx0']}, weak EFX={c['weak']} | "
              f"dominating Y: EFX0={c['efx0_dom']}, weak EFX={c['weak_dom']}{'  <- escapes under weak EFX' if esc else ''}")
    print(f"{escaped} of {len(rows)} dead ends are escaped (weakly dominated by a complete weak-EFX allocation)")

if __name__ == '__main__':
    main()
