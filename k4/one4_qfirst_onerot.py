"""q first plus one rotation (k4/one4.md §23; EVIDENCE).  For every strict profile of every core with one 4-good agent q:
is there a run with q inserted first (k4/c4check.c -Q; the rest of the insertion sequence searched, -i2) on which
LB4r's search with at most one rotation (-r1) finds a valid completion?  Run under three conventions: -w0 -c0 (C4¹'s
own), -w1 -c0, -w1 -c1.  Prints the number of profiles with no success.
    python3 k4/one4_qfirst_onerot.py CERTS.json.gz"""
import os, sys, json, gzip, subprocess, collections
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import lb4_run, c4check_run
CONV = [('-w0', '-c0'), ('-w1', '-c0'), ('-w1', '-c1')]


def job(c):
    out = collections.Counter()
    for w, cc in CONV:
        p = subprocess.run([c4check_run.BIN, '-X', '-u2', '-i2', '-Q', '-o0', '-r1', w, cc, '-f1000000'],
                           input=lb4_run.encode(c['sets'], c['m'], False), capture_output=True, text=True)
        out['%s %s' % (w, cc)] += sum(1 for l in p.stderr.split('\n') if l.startswith('FAIL'))
        tot = sum(int(x.split()[1]) for x in p.stdout.strip().split('\n') if x.strip())
        out['%s %s profiles' % (w, cc)] += tot
    return out


if __name__ == '__main__':
    c4check_run.build()
    print('$ python3 k4/one4_qfirst_onerot.py', *sys.argv[1:], flush=True)
    cs = [c for c in json.load(gzip.open(sys.argv[1], 'rt'))['cores'] if sum(len(s) == 4 for s in c['sets']) == 1]
    from multiprocessing import Pool
    Tl = collections.Counter()
    with Pool(4) as pool:
        for o in pool.imap_unordered(job, cs): Tl.update(o)
    print('  cores with one 4-good agent:', len(cs))
    for w, cc in CONV:
        print('  %s %s: profiles %d, with no q-first run completed by LB4r with one rotation: %d' % (w, cc, Tl['%s %s profiles' % (w, cc)], Tl['%s %s' % (w, cc)]))
