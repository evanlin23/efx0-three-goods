"""Cross-check of k4/one4_b4w_end.py against the brute-force repair search k4/one4_qfirst_repair.py (k4/one4.md §19).
    python3 k4/one4_b4w_end_cross.py CERTS.json.gz [SAMPLE]"""
import sys, json, gzip, collections, random
import os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import one4_b4w_end as b4wt3, one4_qfirst_repair as Q
from one4_qfirst import runs
def job(c):
    out = collections.Counter()
    for cls, l in runs(c, ['-Q']):
        a = b4wt3.count_form(l); b = Q.analyse(l)
        out[(a, 'rotation found' if any(s.startswith('rotate q') for s in b) else 'no rotation')] += 1
    return out
if __name__ == '__main__':
    import c4check_run; c4check_run.build()
    f = sys.argv[1]
    cs = [c for c in json.load(gzip.open(f, 'rt'))['cores'] if sum(len(s) == 4 for s in c['sets']) == 1]
    if len(sys.argv) > 2: random.seed(5); cs = random.sample(cs, int(sys.argv[2]))
    from multiprocessing import Pool
    Tl = collections.Counter()
    with Pool(4) as p:
        for o in p.imap_unordered(job, cs): Tl.update(o)
    print(dict(Tl))
