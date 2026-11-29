"""q-first route, per profile (k4/one4.md §22).  For every strict profile of every core with one 4-good agent q, is some
run with q inserted first covered, either by the theorems of k4/c4.md with A₄⁺(o) (k4/c4check.c -X -P2 -Q -i2: the
profile is not a FAIL line), or by Theorem B₄ʷ-end with hypothesis (b′) (k4/one4_b4w_end.py, on the uncovered q-first
runs)?  Prints the counts and the smallest profile covered by neither.
    python3 k4/one4_qfirst_profiles.py CERTS.json.gz [SAMPLE]"""
import os, sys, json, gzip, collections, random, re, subprocess
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, 'c4tools')); sys.path.insert(0, HERE)
from one4_qfirst import runs
import one4_b4w_end as B, lb4_run, c4check_run


def job(c):
    p = subprocess.run([c4check_run.BIN, '-X', '-P2', '-u2', '-i2', '-Q', '-o0', '-r1', '-w0', '-c0', '-f1000000'],
                       input=lb4_run.encode(c['sets'], c['m'], False), capture_output=True, text=True)
    failv = {re.search(r'vals=(\S+)', l).group(1) for l in p.stderr.split('\n') if l.startswith('FAIL')}
    good = set(); ex = {}
    for cls, l in runs(c, ['-Q']):
        v = re.search(r'vals=(\S+)', l).group(1)
        if v in failv:
            ex.setdefault(v, l)
            if B.count_form(l) == 'count holds': good.add(v)
    bad = failv - good
    out = collections.Counter({'profiles with no q-first run covered by the theorems': len(failv),
                               '  of which some uncovered q-first run satisfies B4w-end (b\')': len(failv & good),
                               '  of which none does': len(bad)})
    small = min((ex[v] for v in bad if v in ex), key=len, default=None)
    return out, small


if __name__ == '__main__':
    c4check_run.build()
    print('$ python3 k4/one4_qfirst_profiles.py', *sys.argv[1:], flush=True)
    cs = [c for c in json.load(gzip.open(sys.argv[1], 'rt'))['cores'] if sum(len(s) == 4 for s in c['sets']) == 1]
    if len(sys.argv) > 2: random.seed(5); cs = random.sample(cs, int(sys.argv[2]))
    from multiprocessing import Pool
    Tl = collections.Counter(); smalls = []
    with Pool(4) as pool:
        for o, sm in pool.imap_unordered(job, cs):
            Tl.update(o)
            if sm: smalls.append(sm)
    for k in ('profiles with no q-first run covered by the theorems', '  of which some uncovered q-first run satisfies B4w-end (b\')', '  of which none does'):
        print(' ', k + ':', Tl[k])
    if smalls: print('  smallest uncovered q-first run of a profile covered by neither:', min(smalls, key=len)[:400])
