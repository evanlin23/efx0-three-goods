"""Lemma Ωᴿ (k4/one4.md §8): Lemma Ω (k4/c4one.md §6, the rising chain from the leader ℓ of x's block β to x), and its
variants Ω_q (ℓ = q) and Ω⁺ ((H3) or (C)), with the realization hypotheses (H4) and (H5′) replaced by (R) or (R*):
    (R)   "ρ's prefix before β; x; x_{s-1}, ..., x_1; ℓ; every other agent in ρ's relative order" is a run of Phase 1;
    (R*)  some order ≺ of the other agents makes "ρ's prefix; x; x_{s-1}, ..., x_1; ℓ; the others in ≺" a run of
          Phase 1, with z ≺ p whenever p ranks Y_z above Y_p.
The other hypotheses ((H1), (H2), (H2c), and (H3) or (C)) are c4omega1.check's own; the part of c4omega1.check from
(H4) to the simulation of ρ' is replaced by source substitution.  What the script then CHECKS (it does not assume): ρ'
gives the rotated picks (x_i -> Y_{x_{i-1}}, ℓ -> b_ℓ, everyone else unchanged), the upgrades replay validly, ℓ's
upgrade with c_ℓ is valid, and omega' <= omega - 1 after envy-free upgrades to a fixpoint (or omega' <= omega with q
unfrozen, variant Ω_q).  Run on the runs no written move of k4/one4.md §2-§4, §7 covers.
    python3 k4/one4_omega_r.py CERTS.json.gz"""
import os, sys, re, json, gzip, types, collections
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, 'c4tools')); sys.path.insert(0, HERE)
import c4omega1 as O, c4trace as T
from one4_psi_u import run_auto
import one4_psi_r as PR

SRC = open(O.__file__).read()
src = SRC[SRC.index('def check(line, x=None):'):SRC.index('def check_psi(line, x):')]
OLD_H3 = """    if any(a_x in above(i) for i in range(n) if i not in (x,) and i not in upg and Y[i] != a_x):
        return 'H3 fails: another agent needs a_x'"""
NEW_H3 = """    _oth = [i for i in range(n) if i != x and i not in upg and Y[i] != a_x and a_x in above(i)]
    if _oth:
        _h3p = any(g != a_x and any(Y[h] == g and h not in chain and h not in upg for h in range(n))
                   and not any(g in above(i) for i in range(n) if i != x and i not in upg) for g in above(x))
        if not _h3p: return 'H3 and C fail'
        TAG[0] = 'C'
    else: TAG[0] = 'H3'"""
assert OLD_H3 in src
src = src.replace(OLD_H3, NEW_H3)
i0 = src.index('    # (H4) the agents of the block off the chain split')
i1 = src.index("    if isinstance(Y2, str): return 'PROOF STEP 1 FAILS: ' + Y2") + len("    if isinstance(Y2, str): return 'PROOF STEP 1 FAILS: ' + Y2")
NEW_R = """    h5, det = 'realized by (R) or (R*)', []
    prefix = [a for a in order if blocks[a] < blocks[x]]
    head = prefix + list(reversed(chain))
    rest = [a for a in order if a not in head]
    Y2 = run_auto(I, head + rest); TAG[1] = 'R'
    if isinstance(Y2, str):
        tail = PR.rstar_order(I, head, rest, above, Y)
        if tail is None: return 'R* fails'
        Y2 = run_auto(I, head + tail); TAG[1] = 'R*'
        if isinstance(Y2, str): return 'PROOF STEP 1 FAILS: the (R*) order is not a run: ' + Y2"""
src = src[:i0] + NEW_R + src[i1:]
M = types.ModuleType('one4_omega_r_impl'); M.__dict__.update({k: getattr(O, k) for k in dir(O) if not k.startswith('__')})
M.run_auto = run_auto; M.PR = PR; M.TAG = ['', '']
exec(compile(src, O.__file__ + ' (patched by k4/one4_omega_r.py)', 'exec'), M.__dict__)


def verdict(l):
    n = len(json.loads(re.search(r'sets=(\S+)', l).group(1)))
    vs = []
    for x in range(n):
        M.TAG[:] = ['', '']
        v = M.check(l, x)
        if v.startswith('hypotheses'): return 'holds [%s%s, %s]' % ('Omega_q' if 'variant' in v else 'Omega', '+' if M.TAG[0] == 'C' else '', M.TAG[1])
        vs.append(v)
    bad = [v for v in vs if 'FAILS' in v]
    if bad: return bad[0]
    return 'R* fails' if 'R* fails' in vs else 'hypotheses fail'


def job(c):
    import one4_firstins as F
    out = []
    for cls, l in PR.collect_job(c):
        if PR.best(l).startswith('holds'): continue
        out.append((cls, verdict(l), F.outcome(l), l))
    return out


if __name__ == '__main__':
    from multiprocessing import Pool
    import c4check_run
    c4check_run.build()
    print('$ python3 k4/one4_omega_r.py', *sys.argv[1:], flush=True)
    cs = [c for c in json.load(gzip.open(sys.argv[1], 'rt'))['cores'] if sum(len(s) == 4 for s in c['sets']) == 1]
    out = []
    with Pool(4) as pool:
        for o in pool.imap_unordered(job, cs): out += o
    print('  runs left after the written moves of k4/one4.md §2-§4 and Lemma Psi-R (§7):', len(out))
    print('  (class, Lemma Omega-R verdict, first-insertion outcome of k4/one4_firstins.py): count')
    Tl = collections.Counter((cls, v.split(':')[0], f) for cls, v, f, _ in out)
    for k in sorted(Tl): print('   ', k, Tl[k])
    for cls, v, f, l in out:
        if 'FAILS' in v: print('FAILURE', v, l[:300])
    print('  total by verdict:', dict(collections.Counter(v.split(':')[0] for _, v, _, _ in out)))
    print('  proof-step failures:', sum('FAILS' in v for _, v, _, _ in out))
