"""The frozen-count identity and the entry move (k4/one4.md §15).  For every uncovered run (one 4-good agent q; KCASE
lines of k4/c4check.c -X -Y as in k4/one4_coverage.py) this script checks
  (I)   omega(P) = m - 2n + |F(P)| and |NA(P)| = |F(P)|;
and tests the ENTRY MOVE: for each entry t (a terminal with N_t nonempty; k4/one4.md §14), insert t at the start of
its block (ρ's earlier blocks unchanged), then process the other agents in ρ's order, each agent that has lost a good
first (P-steps), else the next one (an insertion); then envy-free upgrades to a fixpoint (c4trace, LB4r's -u2).  It
records whether some entry gives key(τ') < key(τ), key = (omega, q frozen, -pos(q)).  EVIDENCE for the target lemma
of §15, not a proof.
    python3 k4/one4_entry_move.py CERTS.json.gz"""
import os, sys, json, gzip, collections
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, 'c4tools')); sys.path.insert(0, HERE)
import c4omega1 as O, c4trace as T
import one4_coverage as CV, one4_firstins as F


def rerun(I, head, rest):
    G = set(range(I.m)); Y2 = [None] * I.n; seq = []
    for a in head:
        Y2[a] = next((g for g in I.ord[a] if g in G), None)
        if Y2[a] is not None: G.discard(Y2[a])
        seq.append(a)
    rr = list(rest); lead = set()
    while rr:
        lost = [a for a in rr if not I.R[a] <= G]
        a = lost[0] if lost else rr[0]
        if not lost: lead.add(a)
        Y2[a] = next((g for g in I.ord[a] if g in G), None)
        if Y2[a] is not None: G.discard(Y2[a])
        rr.remove(a); seq.append(a)
    return Y2, seq, lead


def analyse(l):
    sets, vals, order, blocks, picks, upg, Jpost, w = O.parse(l)
    I = T.Inst(sets, vals); n = I.n; Y = [None if y < 0 else y for y in picks]
    q = next(i for i in range(n) if len(sets[i]) == 4)
    above = lambda i: set(I.ord[i][:I.rank[i][Y[i]]]) if Y[i] is not None else set(I.R[i])
    NA = set().union(*[above(i) for i in range(n) if i not in upg])
    Fz = [i for i in range(n) if i not in upg and Y[i] is not None and Y[i] in NA]
    ident = (w == I.m - 2 * n + len(Fz)) and (len(NA) == len(Fz))
    ents = [t for t in range(n) if t not in upg and t not in Fz and above(t)]
    k0 = (w, 1 if q in Fz else 0, -order.index(q))
    ok = False
    for t in ents:
        prefix = [a for a in order if blocks[a] < blocks[t]]
        leaders0 = {a for a in prefix if a == next(b for b in order if blocks[b] == blocks[a])}
        Y2, seq, lead = rerun(I, prefix + [t], [a for a in order if a not in prefix and a != t])
        st = F.state(I, Y2, seq, leaders0 | lead | {t})
        if (st.omega(), 1 if st.frozen()[q] else 0, -seq.index(q)) < k0: ok = True; break
    return ident, ok, ents == [q]


def job(c):
    out = collections.Counter()
    for cls, l in CV.runs(c):
        if l == 'CAP': continue
        ident, ok, only_q = analyse(l)
        out[(cls, 'identity holds' if ident else 'IDENTITY FAILS', 'entry move lowers the key' if ok else
             ('no entry move works (q the only entry)' if only_q else 'no entry move works'))] += 1
    return out


if __name__ == '__main__':
    from multiprocessing import Pool
    import c4check_run
    c4check_run.build()
    print('$ python3 k4/one4_entry_move.py', *sys.argv[1:], flush=True)
    cs = [c for c in json.load(gzip.open(sys.argv[1], 'rt'))['cores'] if sum(len(s) == 4 for s in c['sets']) == 1]
    Tl = collections.Counter()
    with Pool(4) as pool:
        for o in pool.imap_unordered(job, cs, chunksize=4): Tl.update(o)
    for k in sorted(Tl): print('   ', k, Tl[k])
    tot = sum(Tl.values())
    print('  uncovered runs:', tot, ' identity failures:', sum(c for k, c in Tl.items() if k[1] != 'identity holds'),
          ' entry move lowers the key:', sum(c for k, c in Tl.items() if k[2] == 'entry move lowers the key'))
