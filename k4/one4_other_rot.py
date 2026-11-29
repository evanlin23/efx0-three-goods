"""The profiles the q-first route misses (k4/one4.md §22, 104 at n = 5): which single rotation completes them
(k4/one4.md §24; EVIDENCE, brute force).  For each strict profile with no q-first run covered by the theorems of
k4/c4.md (k4/c4check.c -X -P2 -Q -i2) and no uncovered q-first run satisfying Theorem B₄ʷ-end (b′), take every
uncovered q-first run (KCASE lines, k4/one4_qfirst.py) and try every rotation of LB₄ʳ's form:
  a frozen agent k; a need chain k = x_0 -> x_1 -> ... -> x_s = t (each x_i needs Y_{x_{i-1}}) ending at a terminal t
  (not frozen, not upgraded); each x_i takes Y_{x_{i-1}}, t's pick is released, k takes a nonempty base
  O ⊆ R_k ∩ (J ∪ {Y_t}) and is upgraded;
then every owner o (or none), the free goods placed into the slots of the rotated state (one per terminal, two per agent
without a pick) and o's bundle, each placement checked by k3algo.raw_efx0.  Prints, per profile, the rotations that
work, classified by (k = q or not, k's role, chain length, |O|, owner's role), and the smallest example of each class.
    python3 k4/one4_other_rot.py CERTS.json.gz"""
import os, sys, re, json, gzip, itertools, collections, subprocess
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, 'c4tools')); sys.path.insert(0, HERE)
sys.path.insert(0, os.path.join(HERE, '..', 'k3'))
import c4omega1 as O, c4trace as T, k3algo as K
from one4_qfirst import runs
import one4_b4w_end as B, lb4_run, c4check_run


def state(l):
    sets, vals, order, blocks, picks, upg, Jpost, w = O.parse(l)
    I = T.Inst(sets, vals); n = I.n; m = I.m
    Y = [None if y < 0 else y for y in picks]
    v = [dict(zip(s, x)) for s, x in zip(sets, vals)]
    ub = {k: frozenset(g for g in range(m) if h >> g & 1) for k, h in upg.items()}
    base = [ub.get(i, frozenset([Y[i]]) if Y[i] is not None else frozenset()) for i in range(n)]
    J = frozenset(g for g in range(m) if Jpost >> g & 1)
    return sets, vals, order, blocks, I, v, Y, set(upg), base, J, w


def needs(I, v, i, b, upgd):
    """goods agent i values more than its base b (picks: the goods ranked above the pick)"""
    if not upgd:
        if not b: return set(I.R[i])
        y = next(iter(b)); return set(I.ord[i][:I.rank[i][y]])
    vb = sum(v[i].get(g, 0) for g in b)
    return {g for g in I.R[i] if g not in b and v[i][g] > vb}


def completes(n, m, v, base, owner, slots):
    held = set().union(*base)
    Jf = [g for g in range(m) if g not in held]
    cap = dict(slots)
    places = list(cap) + ([owner] if owner is not None else [])
    for lab in itertools.product(places, repeat=len(Jf)):
        cnt = collections.Counter(x for x in lab if x != owner)
        if any(cnt[x] > cap[x] for x in cnt): continue
        X = [None] * m
        for i in range(n):
            for g in base[i]: X[g] = i
        for g, x in zip(Jf, lab): X[g] = x
        if K.raw_efx0(n, m, v, X): return True
    return False


def rotations(l):
    sets, vals, order, blocks, I, v, Y, upg, base, J, w = state(l)
    n, m = I.n, I.m
    q = next(i for i in range(n) if len(sets[i]) == 4)
    nd = [needs(I, v, i, base[i], i in upg) for i in range(n)]
    NA = set().union(*nd)
    Fz = {i for i in range(n) if i not in upg and Y[i] is not None and Y[i] in NA}
    Tm = [i for i in range(n) if i not in upg and i not in Fz]
    r = max((i for i in Tm if nd[i]), key=lambda i: order.index(i), default=None)
    role = lambda x: 'q' if x == q else ('r' if x == r else ('frozen' if x in Fz else ('terminal' if x in Tm else 'upgraded')))
    out = []
    def rec(ch):
        z = ch[-1]
        if len(ch) > 1 and z in Tm: chains.append(list(ch)); return
        if len(ch) > 1 and z not in Fz: return
        for u in range(n):
            if u in ch or u in upg or Y[z] is None or Y[z] not in nd[u]: continue
            rec(ch + [u])
    for k in sorted(Fz):
        chains = []; rec([k])
        for ch in chains:
            t = ch[-1]
            Wt = set(J) | set(base[t])
            avail = sorted(I.R[k] & Wt)
            for kk in range(len(avail), 0, -1):
                for Ok in itertools.combinations(avail, kk):
                    b2 = list(base)
                    for i in range(1, len(ch)): b2[ch[i]] = frozenset([Y[ch[i - 1]]])
                    b2[k] = frozenset(Ok)
                    up2 = set(upg) | {k}
                    nd2 = [needs(I, v, i, b2[i], i in up2) for i in range(n)]
                    NA2 = set().union(*nd2)
                    held = set().union(*b2); J2 = set(range(m)) - held
                    valid = not (J2 & NA2) and not any(b2[i] & NA2 for i in up2)
                    fz2 = {i for i in range(n) if i not in up2 and b2[i] and next(iter(b2[i])) in NA2}
                    for o in [None] + list(range(n)):
                        slots = [(i, 1 if b2[i] else 2) for i in range(n) if i != o and i not in up2 and i not in fz2]
                        if completes(n, m, v, b2, o, slots):
                            out.append(dict(k=role(k), kq=(k == q), s=len(ch) - 1, t=role(t), O=kk, Ofull=(kk == len(avail)),
                                            OhasYt=bool(set(Ok) & set(base[t])), owner=('none' if o is None else
                                            ('k' if o == k else role(o))), valid=valid, ch=ch, Ok=Ok, o=o))
                            break
    return out


def job(c):
    p = subprocess.run([c4check_run.BIN, '-X', '-P2', '-u2', '-i2', '-Q', '-o0', '-r1', '-w0', '-c0', '-f1000000'],
                       input=lb4_run.encode(c['sets'], c['m'], False), capture_output=True, text=True)
    failv = {re.search(r'vals=(\S+)', l).group(1) for l in p.stderr.split('\n') if l.startswith('FAIL')}
    if not failv: return []
    byv = collections.defaultdict(list)
    for cls, l in runs(c, ['-Q']):
        vv = re.search(r'vals=(\S+)', l).group(1)
        if vv in failv: byv[vv].append(l)
    out = []
    for vv, ls in byv.items():
        if any(B.count_form(l) == 'count holds' for l in ls): continue
        res = [(l, rotations(l)) for l in ls]
        out.append((vv, res))
    return out


def cls(x):
    return ('k=q' if x['kq'] else 'k=%s' % x['k'], 's=%d' % x['s'], 't=%s' % x['t'], '|O|=%d%s%s' % (x['O'], ' all' if x['Ofull'] else '', ' with B_t' if x['OhasYt'] else ''),
            'owner=%s' % x['owner'], 'valid' if x['valid'] else 'INVALID')


if __name__ == '__main__':
    from multiprocessing import Pool
    c4check_run.build()
    print('$ python3 k4/one4_other_rot.py', *sys.argv[1:], flush=True)
    cs = [c for c in json.load(gzip.open(sys.argv[1], 'rt'))['cores'] if sum(len(s) == 4 for s in c['sets']) == 1]
    prof = []
    with Pool(4) as pool:
        for o in pool.imap_unordered(job, cs): prof += o
    print('  profiles covered by neither the theorems nor B4w-end (b\'):', len(prof))
    print('  of which some uncovered q-first run has a working rotation:', sum(any(r for _, r in res) for _, res in prof))
    P = collections.Counter(); R = collections.Counter(); ex = {}
    for vv, res in prof:
        seen = set()
        for l, rs in res:
            for x in rs:
                c_ = cls(x); R[c_] += 1
                if c_ not in seen: seen.add(c_); P[c_] += 1
                if c_ not in ex or len(l) < len(ex[c_][0]): ex[c_] = (l, x)
    print('  rotation classes (k, chain length, chain end, base O, owner, validity): profiles / runs')
    for c_, k_ in sorted(P.items(), key=lambda t: -t[1]): print('   ', ' '.join(c_), ':', k_, '/', R[c_])
    print('  profiles by the set of classes of k (q, other):', dict(collections.Counter(
        tuple(sorted({('q' if x['kq'] else x['k']) for _, rs in res for x in rs})) for _, res in prof)))
    for c_, (l, x) in sorted(ex.items(), key=lambda t: -P[t[0]]):
        print('  EXAMPLE', ' '.join(c_), '| chain', x['ch'], 'O', x['Ok'], 'owner', x['o'], '|', l[:330])
