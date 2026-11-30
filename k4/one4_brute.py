"""Every uncovered q-first run as a (profile, run) pair (k4/one4.md §33; written by the referee of k4/one4_referee.md).
k4/one4_qfirst.runs() reads KCASE lines of k4/c4check.c, which enumerates profiles lazily: one KCASE line is one
representative profile of a leaf of its type-set split.  With -b every profile is its own leaf, so the KCASE lines are
all (profile, q-first run) pairs.  On each, evaluate Theorem B₄ʷ-end (b′) (k4/one4_b4w_end.count_form), and where it
fails Corollary S (k4/one4_shared.lemma_s), Lemma F (k4/one4_fall_f1.lemma_f) and the fall with owner k
(k4/one4_fall.falls), with the repository's own checkers.  Also counts the lazy representatives for comparison.
    python3 k4/one4_brute.py CERTS.json.gz [SAMPLE]"""
import sys, json, gzip, collections, re, random, os
REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, REPO + '/k4/c4tools'); sys.path.insert(0, REPO + '/k4'); sys.path.insert(0, REPO + '/k3')
os.chdir(REPO)
from one4_qfirst import runs
import one4_b4w_end as B, one4_shared as SH, one4_fall_f1 as FF, one4_fall as FA, c4check_run


def job(c):
    lazy = runs(c, ['-Q'])
    brute = runs(c, ['-Q', '-b'])
    key = lambda l: re.sub(r' upg=.*', '', l)
    L = {key(l) for _, l in lazy}
    res = collections.Counter(); bad = []
    res['lazy'] = len(L)
    seen = set()
    for cls, l in brute:
        k = key(l)
        if k in seen: continue
        seen.add(k)
        res['brute'] += 1
        res['brute class ' + cls] += 1
        if B.count_form(l) == 'count holds': res['B4w-end'] += 1; continue
        s = SH.lemma_s(l); f = FF.lemma_f(l)
        _, fs = FA.falls(l)
        fk = any(isinstance(x[2], set) and 'k' in x[2] for x in fs)
        res[('not B4w-end', 'CorS ' + s, 'LemF ' + f, 'fall-k ' + str(fk))] += 1
        if s != 'holds' and f != 'holds':
            bad.append(l)
    return res, bad


if __name__ == '__main__':
    c4check_run.build()
    print('$ python3 k4/one4_brute.py', *sys.argv[1:], flush=True)
    cs = [c for c in json.load(gzip.open(sys.argv[1], 'rt'))['cores'] if sum(len(s) == 4 for s in c['sets']) == 1]
    if len(sys.argv) > 2: random.seed(7); cs = random.sample(cs, int(sys.argv[2]))
    from multiprocessing import Pool
    T = collections.Counter(); bad = []
    with Pool(int(os.environ.get('WORKERS', '2'))) as p:
        for r, b in p.imap_unordered(job, cs):
            T.update(r); bad += b
    for k, v in sorted(T.items(), key=str): print(k, v)
    print('runs covered by none of B4w-end, Corollary S, Lemma F:', len(bad))
    for l in sorted(bad, key=len)[:10]: print('BAD', l[:420])
