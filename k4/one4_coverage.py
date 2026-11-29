"""Coverage of the written moves of k4/one4.md over every uncovered run (one 4-good agent, LB's P-step key, every
insertion sequence; the KCASE lines of k4/c4check.c -X -Y, classes 1-5, deduplicated as in k4/one4_residual.py).
For each run, the first move that applies, in this order:
  refereed   Lemma Ω (any x, with Ω_q) or Lemma Ψ (any x, with Ψ_q)          (k4/c4one.md §6; k4/c4tools/c4omega1.py)
  plus       Lemma Ω⁺, Ψ⁺, Ψ⁺⁺                                                 (k4/one4.md §2; k4/one4_omega_plus.py)
  psi-u      Lemma Ψᵘ, with (R) or (R*)                                         (§4, §11; k4/one4_psi_u.py)
  psi-R      Lemma Ψᴿ with its variants, including Ψ⁰ and Ψᶠ, weak (Ψ2)         (§7-§8, §11; k4/one4_psi_r.py)
  psi-d      Lemma Ψᵈ                                                           (§9; k4/one4_psi_d.py)
  delta      Lemma Δ                                                            (§10; k4/one4_delta.py)
  none       no written move.
Each checker verifies its own proof steps; any proof-step failure is printed.  No first-insertion (B4w) search here.
    python3 k4/one4_coverage.py CERTS.json.gz"""
import os, sys, re, json, gzip, subprocess, collections
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, 'c4tools')); sys.path.insert(0, HERE)
import c4omega1 as O
import lb4_run, c4check_run


def runs(c):
    seen = set(); out = []
    for K in (1, 2, 3, 4, 5):
        p = subprocess.run([O.BIN, '-X', '-Y', '-P2', '-u2', '-i20', '-o0', '-r1', '-w0', '-c0', '-f3', '-Z3', '-K%d' % K,
                            '-KL100000'], input=lb4_run.encode(c['sets'], c['m'], False), capture_output=True, text=True)
        k = 0
        for l in p.stderr.split('\n'):
            if not l.startswith('KCASE'): continue
            key = (K, l.split(' upg=')[0])
            if key in seen: continue
            seen.add(key); out.append((O.CLS[K], l)); k += 1
        if k >= 100000: out.append((O.CLS[K], 'CAP'))
    return out


def classify(l):
    import one4_omega_plus as P, one4_psi_u as PU, one4_psi_r as PR, one4_psi_d as PD, one4_delta as DL
    n = len(json.loads(re.search(r'sets=(\S+)', l).group(1)))
    fails = []
    if any(O.check(l, x).startswith('hypotheses') for x in range(n)) or \
       any(O.check_psi(l, x).startswith('Psi hypotheses hold') for x in range(n)): return 'refereed', fails
    v = P.verdict(l, False)
    if v.startswith('omega drops'): return 'plus', fails
    if v.startswith('PROOF'): fails.append(v)
    vs = [PU.check(l, x) for x in range(n)]
    if any(s.startswith('Psi-u holds') for s in vs): return 'psi-u', fails
    fails += [s for s in vs if 'FAILS' in s and s.split(':')[0] in ('REALIZATION FAILS', 'COUNT FAILS') and False]
    v = PR.best(l)
    if v.startswith('holds'): return 'psi-R', fails
    if 'FAILS' in v: fails.append(v)
    v = PD.verdict(l)
    if v == 'holds': return 'psi-d', fails
    if 'FAILS' in v: fails.append(v)
    v = DL.check(l)
    if v.startswith('holds'): return 'delta', fails
    if 'FAILS' in v: fails.append(v)
    return 'none', fails


def job(c):
    out = []
    for cls, l in runs(c):
        if l == 'CAP': out.append((cls, 'CAP', [], '')); continue
        m, f = classify(l)
        out.append((cls, m, f, l))
    return out


if __name__ == '__main__':
    from multiprocessing import Pool
    c4check_run.build()
    print('$ python3 k4/one4_coverage.py', *sys.argv[1:], flush=True)
    cs = [c for c in json.load(gzip.open(sys.argv[1], 'rt'))['cores'] if sum(len(s) == 4 for s in c['sets']) == 1]
    print('  cores with one 4-good agent:', len(cs), flush=True)
    Tl = collections.Counter(); fails = []; ex = {}
    with Pool(4) as pool:
        for o in pool.imap_unordered(job, cs, chunksize=4):
            for cls, m, f, l in o:
                Tl[(cls, m)] += 1; fails += [(x, l) for x in f]
                if m == 'none' and (cls not in ex or len(l) < len(ex[cls])): ex[cls] = l
    tot = sum(c for (cls, m), c in Tl.items() if m != 'CAP')
    print('  uncovered runs:', tot, ' classes capped at 100000 lines per core:', sum(c for (cls, m), c in Tl.items() if m == 'CAP'))
    for k in sorted(Tl): print('   ', k, Tl[k])
    by = collections.Counter()
    for (cls, m), c in Tl.items():
        if m != 'CAP': by[m] += c
    print('  by first applicable move:', dict(by))
    print('  written moves (all but none): %d of %d (%.1f%%)' % (tot - by['none'], tot, 100.0 * (tot - by['none']) / max(tot, 1)))
    print('  proof-step failures:', len(fails))
    for x, l in fails[:5]: print('FAILURE', x, l[:300])
    for cls, l in sorted(ex.items()): print('  smallest run with no written move [%s]: %s' % (cls, l[:400]))
