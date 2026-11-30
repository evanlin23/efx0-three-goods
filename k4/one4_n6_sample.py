"""n = 6 random-sample stress test of the facts about uncovered q-first runs (k4/one4.md §19-§31), for k = 4 cores with
exactly one 4-good agent q.  EVIDENCE only: a sample, not an enumeration (the exhaustive n = 6 run of k4/one4_qfirst.py
costs over 2 hours per core).

Sample (fixed seed SEED, reproducible; the sampled inputs are saved with --inputs).
  - Cores: the cores of results/k4_certs_6_n4_1.json.gz (the certified list of n = 6 k = 4 cores with exactly one
    4-good agent, 26,866 cores; k4/check4.py checks it is complete), all of them by default (--cores=N: a seeded random
    N of them).
  - Profiles: for each core, P distinct strict profiles (--profiles=P), drawn uniformly from the product of the
    per-agent type lists check4.core_domains(sets, m, False), the same lists lb4_run.encode gives c4check: strict
    balanced types, and for a 4-good agent with two private goods p, p' also v(p) + v(p') < the other two.  Core idx
    uses random.Random(SEED * 1000003 + idx); a profile is one randrange(len(domain_i)) per agent in agent order,
    redrawn if already drawn.  Each profile is encoded for k4/c4check.c with one type per agent (T = 1).
Runs (k4/c4check.c with the flags of one4_qfirst.runs: -X -Y -P2 -u2 -i20 -o0 -r1 -w0 -c0 -f3 -Z3 -K<K> -KL100000 -Q).
  - Stage 1: one pass (-K2) over all P profiles of a core, as P one-profile cores.  A profile has an uncovered q-first
    run iff its stdout line has fails > 0 (with -P2 a run is a success only if proved; with -Q -Z3 the changes tried
    rerun the same q-first run, so no change covers it).  Checked per core: fails = (runs with omega >= 1) -
    proved_with_Aplus_any_owner and C4Y non-proved - fails = proved_ext - proved (C4CHK counters), and every c4check
    -X violation counter (*VIOL*) is 0.
  - Stage 2: on the profiles with fails > 0, the five passes K = 1..5 of one4_qfirst.runs, KCASE lines deduplicated as
    there (by K and the line up to " upg=").  Checked per profile: at most fails raw KCASE lines, at most the C4Y count
    of each class, and no KNEW line; fails minus the raw KCASE lines (failing runs of classes no -K prints) is counted.
  - Every --validate-every-th core (default 97) also runs stage 2 on all its profiles: it must find no KCASE line
    outside the profiles of stage 1.
Checks on each distinct KCASE line (the existing functions, imported, not copied):
  1. B₄ʷ-end or a fall: one4_b4w_end.count_form(l) == 'count holds', or one4_fall.falls(l) has a fall with owner k (as
     one4_fall.job decides it).
  2. Lemma D: one4_deficit.deficit(l) = (ρ(q), #T₀, β, deficit, bound); deficit <= bound; also #T₀ = 1, ρ(q) <= 2 and
     deficit <= 2 (always at n <= 5).
  3. The case split (k4/one4.md §30-§31): B₄ʷ-end with (s2) (one4_b4w_end_s123.analyse has 's2 True'); Corollary P
     (ω = 1 and some two-good O ⊆ R_q ∩ J with v_q(O) > v_q(a_q)); Corollary S⁺ (one4_shared_plus.hyp ok); Lemma F
     (one4_fall_f1.lemma_f == 'holds'); the two-junk fallback (one4_b4w_end_fallback.analyse).  Lists the runs covered
     by none, and counts the runs covered only by the fallback, at ω >= 2.
  4. One pair: when (s2) fails and some O ⊆ Q = R_q ∩ J has v_q(O) > v_q(a_q), exactly one exposed 3-good leader x
     (x ≠ q, not upgraded, first of its block, threatened by W = J ∪ B_r with its base) has {b_x, c_x} ⊆ Q.
  5. New structure against n <= 5 (BASELINE below: the keys the same code sees on every uncovered q-first run of
     results/k4_certs_3.json.gz, k4_certs_4_n4_1.json.gz and k4_certs_5_n4_1.json.gz, by --full).
Proof-failure checks the scripts contain, all run: one4_fall.falls (raw_efx0 of each certified completion; raises),
one4_a4s.analyse (raw_efx0 of each owner A₄ˢ certifies), one4_fall_f1.lemma_f (accounting identity, raw_efx0),
one4_shared.lemma_s (raw_efx0), one4_lemma_p.check (ω' <= ω - 1, fallback at ω = 1), one4_shared_plus.job's checks
(S⁺ hypotheses => A₄ˢ(r) certifies; the F2 derivation), plus c4check's own -X violation counters.
    python3 k4/one4_n6_sample.py [--profiles=P] [--cores=N] [--jobs=J] [--validate-every=V] [--log=PATH] [--inputs=PATH]
    python3 k4/one4_n6_sample.py --full=CERTS.json.gz [--jobs=J]     (every KCASE line of one4_qfirst.runs, exhaustive)
    python3 k4/one4_n6_sample.py --reanalyse=INPUTS.json.gz [--jobs=J]   (the checks again on the saved KCASE lines, with
                                                                  the breakdowns behind the flagged classes; no c4check)
The log results/k4_one4_n6_sample.log is the default run (python3 k4/one4_n6_sample.py --profiles=2500 --jobs=3,
about 28 minutes on 3 workers) followed by the --reanalyse output on its inputs file."""
import os, sys, re, json, gzip, time, random, itertools, collections, subprocess, traceback
HERE = os.path.dirname(os.path.abspath(__file__)); ROOT = os.path.dirname(HERE)
sys.path[:0] = [os.path.join(HERE, 'c4tools'), HERE, os.path.join(ROOT, 'k3')]
import c4omega1 as O, check4, c4check_run
import one4_qfirst as QF, one4_b4w_end as B, one4_fall as FL, one4_deficit as DF, one4_b4w_end_s123 as S123
import one4_b4w_end_fallback as FB, one4_lemma_p as LP, one4_shared_plus as SP, one4_shared as SH
import one4_fall_f1 as F1, one4_a4s as A, one4_other_rot as OR
from one4_b4w_end import threatened

SEED = 20261130
CERTS6 = os.path.join(ROOT, 'results', 'k4_certs_6_n4_1.json.gz')
FLAGS = ['-X', '-Y', '-P2', '-u2', '-i20', '-o0', '-r1', '-w0', '-c0', '-f3', '-Z3']     # one4_qfirst.runs, before -K
CLSNAME = {'G2': 1, 'G1F_nochain': 2, 'G1F_cond': 3, 'G1T_Tc': 4, 'G1T_Tb': 5}            # c4check's -Y names -> K
FALLBACK_HOLDS = 'fallback (|O| = 2, J′ fits) holds'

# one4_a4s.analyse and one4_deficit.deficit are called by several checks on the same line: keep the last result
def _last(f):
    memo = {}
    def g(l):
        if l not in memo: memo.clear(); memo[l] = f(l)
        return memo[l]
    return g
A.analyse = _last(A.analyse)
DF.deficit = _last(DF.deficit)


def c4(inp, K):
    p = subprocess.run([O.BIN] + FLAGS + ['-K%d' % K, '-KL100000', '-Q'], input=inp, capture_output=True, text=True)
    if p.returncode: raise RuntimeError('c4check exit %d: %s' % (p.returncode, p.stderr[-500:]))
    return p.stdout, p.stderr


def per_profile(out, err, npr):
    """split c4check's output over npr one-profile cores: fails, KCASE/FAIL/KNEW/other lines, C4Y counts, VIOL counters"""
    so = [l for l in out.split('\n') if l.startswith('total ')]
    if len(so) != npr: raise RuntimeError('%d result lines for %d profiles' % (len(so), npr))
    per = [{'fails': int(l.split()[7]), 'KCASE': [], 'FAIL': [], 'KNEW': [], 'other': [], 'c4y': collections.Counter(),
            'viol': 0} for l in so]
    c = 0
    for l in err.split('\n'):
        if not l: continue
        tag = l.split(' ', 1)[0]
        if tag == 'C4CHK':
            per[c]['viol'] = sum(int(v) for v in re.findall(r'VIOL\w*=(\d+)', l)); c += 1
        elif tag == 'C4Y':
            kv = dict(x.split('=') for x in l.split()[1:])
            if kv['cls'] != 'proved': per[c - 1]['c4y'][kv['cls']] += int(kv['n'])
        elif tag in ('KCASE', 'FAIL', 'KNEW'): per[c][tag].append(l)
        else: per[c]['other'].append(l)
    if c != npr: raise RuntimeError('%d C4CHK lines for %d profiles' % (c, npr))
    return per


def stage1_totals(out, err, npr):
    """the cheap per-profile parse of stage 1: fails per profile, and batch totals of the checks"""
    so = [l for l in out.split('\n') if l.startswith('total ')]
    if len(so) != npr: raise RuntimeError('%d result lines for %d profiles' % (len(so), npr))
    fails = [int(l.split()[7]) for l in so]
    viol = sum(int(v) for v in re.findall(r'VIOL\w*=(\d+)', err))
    cnt = lambda k: sum(int(v) for v in re.findall(r' %s=(\d+)' % k, err))
    # c4check passes proved = A4/B4/B4w/A4T or A4+(r) to its -Y classifier, while -P2 also accepts A4+(o) for another
    # owner o: so fails = (runs with omega >= 1) - proved_ext, and the C4Y non-proved runs exceed fails by
    # proved_ext - proved (runs proved only by A4+(o), o != r)
    w1, pr_, ext = cnt('omega_ge1'), cnt('proved'), cnt('proved_with_Aplus_any_owner')
    c4y_np = sum(int(n) for c, n in re.findall(r'^C4Y first=\d cls=(\S+) mask=\d+ n=(\d+)$', err, re.M) if c != 'proved')
    ident = sum(fails) == w1 - ext and c4y_np - sum(fails) == ext - pr_
    other = [l for l in err.split('\n') if l and l.split(' ', 1)[0] not in ('C4CHK', 'C4Y', 'FAIL', 'KCASE', 'KNEW')]
    return fails, viol, ident, other


def stage2(inps):
    """the five passes of one4_qfirst.runs on the given one-profile inputs; per profile the distinct KCASE lines (K, l)"""
    npr = len(inps); inp = ''.join(inps)
    seen = [set() for _ in range(npr)]; kc = [[] for _ in range(npr)]
    raw = [collections.Counter() for _ in range(npr)]; c4y = None; knew = 0; other = []
    for K in (1, 2, 3, 4, 5):
        out, err = c4(inp, K)
        per = per_profile(out, err, npr)
        if c4y is None: c4y = [p['c4y'] for p in per]
        for i, p in enumerate(per):
            knew += len(p['KNEW']); other += p['other']
            for l in p['KCASE']:
                raw[i][K] += 1
                key = (K, l.split(' upg=')[0])
                if key in seen[i]: continue
                seen[i].add(key); kc[i].append((O.CLS[K], l))
    return kc, raw, c4y, knew, other


# ---------------------------------------------------------------------------------------------------- per-line checks
def guard(errs, name, f, *a):
    try: return f(*a)
    except Exception as e:
        errs.append('%s: %s' % (name, ''.join(traceback.format_exception_only(type(e), e)).strip()[:300])); return None


def pair_count(l):
    """fact 4: the 3-good leaders x ≠ q, not upgraded, with {b_x, c_x} ⊆ Q = R_q ∩ J; those exposed w.r.t. W = J ∪ B_r;
    and any agent x ≠ q, not upgraded, exposed, with {b_x, c_x} ⊆ Q"""
    sets, vals, order, blocks, I, v, Y, upg, base, J, w = OR.state(l)
    n = I.n; q = next(i for i in range(n) if len(sets[i]) == 4)
    r = max((i for i in range(n) if i not in upg), key=order.index)
    W = sorted(set(J) | set(base[r])); Q = set(I.R[q]) & set(J)
    lead = {}
    for a in order: lead.setdefault(blocks[a], a)
    inQ = lambda x: set(I.ord[x][1:3]) <= Q
    L = [x for x in range(n) if x != q and x not in upg and len(sets[x]) == 3 and lead[blocks[x]] == x and inQ(x)]
    LE = [x for x in L if threatened(I, x, W, sorted(base[x]))]
    AE = [x for x in range(n) if x != q and x not in upg and inQ(x) and threatened(I, x, W, sorted(base[x]))]
    aq = I.ord[q][0]
    two = any(v[q][a] + v[q][b] > v[q][aq] for a, b in itertools.combinations(sorted(Q), 2))
    return dict(nL=len(L), nLE=len(LE), nAE=len(AE), x_is_r=(r in LE), Q=len(Q), Yr_in_Rq=(Y[r] is not None and Y[r] in I.R[q]),
                two=two, w=w, q_holds_top=(Y[q] == aq))


def analyse_line(cls, l):
    E = []
    rec = dict(l=l, cls=cls, errs=E)
    p = O.parse(l); sets, order, w = p[0], p[2], p[7]
    q = next(i for i in range(len(sets)) if len(sets[i]) == 4)
    rec['qfirst'] = order[0] == q; rec['w'] = w
    # fact 1
    rec['b4'] = guard(E, 'count_form', B.count_form, l) == 'count holds'
    rec['b4J'] = guard(E, 'count_form --J', B.count_form, l, True) == 'count holds'      # O ⊆ R_q ∩ J only
    fs = None
    try: _, fs = FL.falls(l)
    except RuntimeError as e:
        if 'PROOF FAILS' in str(e): rec['fall_proof_fail'] = True
        else: E.append('falls: %r' % e)
    except Exception as e: E.append('falls: %r' % e)
    if fs is not None:
        rec['fk'] = any(isinstance(x[2], set) and 'k' in x[2] for x in fs)
        rec['fo'] = any(isinstance(x[2], set) and x[2] for x in fs)
        rec['fallcat'] = 'fall, owner k' if rec['fk'] else ('fall, other owner' if rec['fo'] else ('no fall' if not fs else 'fall fails'))
    else: rec['fk'] = rec['fo'] = False; rec['fallcat'] = 'ERROR'
    # fact 2
    d = guard(E, 'deficit', DF.deficit, l)
    rec['rq'], rec['t0'], rec['beta'], rec['ds'], rec['bound'] = d if d else (None,) * 5
    a = guard(E, 'a4s', A.analyse, l)
    rec['a4s_fail'] = bool(a) and any(x[2] is False for x in a[1].values())
    # fact 3
    fb = guard(E, 'fallback', FB.analyse, l)
    rec['s123'], rec['fb'] = (fb[0], fb[1] == FALLBACK_HOLDS) if fb else ('ERROR', False)
    pc = guard(E, 'pair_count', pair_count, l) or {}
    rec['pair'] = pc
    rec['cP'] = w == 1 and bool(pc.get('two'))
    h = guard(E, 'shared_plus.hyp', SP.hyp, l)
    rec['cSp'], rec['f2'] = (h[0], h[1]) if h else (False, False)
    rec['lf'] = guard(E, 'lemma_f', F1.lemma_f, l)
    rec['cF'] = rec['lf'] == 'holds'
    rec['oex'] = guard(E, 'oexists', SH.oexists, l)
    rec['ls'] = guard(E, 'lemma_s', SH.lemma_s, l)
    rec['cl25'] = "B4w-end (b')" if rec['b4'] else ('F2' if rec['oex'] else 'F1')
    lp = guard(E, 'lemma_p', LP.check, l)
    rec['lp_viol'] = (lp['VIOLATION'], lp['FALLBACK VIOLATION']) if lp is not None else (0, 0)
    # one4_shared_plus.job's checks
    sp = []
    if rec['cSp'] and a:
        dp, ds_, okc, ne, nf = a[1][a[0]]
        if ds_ > 0 or okc is False: sp.append('S+ hypotheses hold, owner r not certified')
    if rec['f2'] and not rec['cSp']: sp.append('F2 structure without S+ hypotheses')
    if rec['ls'] == 'holds' and not rec['b4'] and not rec['f2']: sp.append('class F2 run without the F2 structure')
    rec['sp_viol'] = sp
    return rec


# ------------------------------------------------------------------------------------------------- n <= 5 baseline
# keys seen by this script's --full on every uncovered q-first run at n = 3, 4, 5 (results/k4_one4_*_n{3,4,5}.log agree)
BASELINE = {
    'class': {'q frozen, no chain to r'},
    'deficit': {(2, 1, 0, 1, 1), (2, 1, 0, 0, 1), (2, 1, 0, -1, 1), (1, 1, 1, 0, 1), (1, 1, 1, 1, 1), (2, 1, 1, 0, 2),
                (2, 1, 1, 1, 2), (2, 1, 1, 2, 2)},
    's123': {'s1 True s2 True s3 True', 's1 True s2 False s3 True', 'no O in J worth more than a_q'},
    'lemma F': {("B4w-end (b')", 'F-a fails'), ("B4w-end (b')", 'F-b fails'), ('F1', 'holds'), ('F2', 'F-a fails')},
    'fall': {("B4w-end (b')", 'no fall'), ("B4w-end (b')", 'fall fails'), ("B4w-end (b')", 'fall, other owner'),
             ("B4w-end (b')", 'fall, owner k'), ('-', 'fall, owner k')},
    'omega': {1, 2, 3, 4},
    'cover': {('B4w-end (s2)', 'Corollary P', 'Corollary S+', 'fallback'), ('B4w-end (s2)', 'Corollary P', 'fallback'),
              ('B4w-end (s2)', 'Corollary S+'), ('B4w-end (s2)', 'fallback'), ('B4w-end (s2)',),
              ('Corollary P', 'Corollary S+', 'fallback'), ('Corollary P', 'fallback'), ('Corollary S+',), ('Lemma F',),
              ('fallback',), ()},
    # the (s2)-fails runs with a valid O: (beta, |Q|, Y_r in R_q, omega, two-good valid O, the pair's leader is r)
    's2 table': {(0, 2, True, 1, True, True), (0, 2, True, 2, True, True), (1, 2, False, 1, True, False),
                 (1, 2, True, 1, True, False), (1, 3, False, 1, False, False), (1, 3, False, 1, True, False),
                 (1, 3, False, 2, False, False), (1, 3, False, 2, True, False)},
    # the runs covered by none of the five (720 at n = 5): (s123, Lemma F, B4w-end (b'), B4w-end (b') with O ⊆ J)
    'uncovered': {('no O in J worth more than a_q', 'F-b fails', True, False)},
}


def keys(r):
    return {'class': r['cls'], 'deficit': (r['rq'], r['t0'], r['beta'], r['ds'], r['bound']), 's123': r['s123'],
            'lemma F': (r['cl25'], r['lf']), 'fall': ("B4w-end (b')" if r['b4'] else '-', r['fallcat']), 'omega': r['w'],
            'cover': cover(r), 's2 table': s2key(r), 'uncovered': ukey(r)}


def s2key(r):
    pc = r['pair']
    if not ('s2 False' in r['s123'] and r['oex']): return None
    return (r['beta'], pc['Q'], pc['Yr_in_Rq'], r['w'], pc['two'], pc['x_is_r'])


def ukey(r):
    return None if cover(r) else (r['s123'], r['lf'], r['b4'], r['b4J'])


def cover(r):
    return tuple(nm for nm, ok in (('B4w-end (s2)', 's2 True' in r['s123']), ('Corollary P', r['cP']),
                                    ('Corollary S+', r['cSp']), ('Lemma F', r['cF']), ('fallback', r['fb'])) if ok)


def flags(r):
    """(kind, name) of every failure, proof failure and new-structure class of the run"""
    out = []
    F = lambda kind, name: out.append((kind, name))
    if r['errs']: F('ERROR', 'exception in a check')
    if not r['qfirst']: F('FAIL', 'q not inserted first')
    if not (r['b4'] or r['fk']): F('FAIL', 'fact 1: neither B4w-end (b′) nor a fall with owner k')
    if r['ds'] is not None and r['ds'] > r['bound']: F('FAIL', 'fact 2: Lemma D violated (deficit > bound)')
    if not cover(r):
        F('FAIL', 'fact 3: covered by none of (s2), Corollary P, Corollary S+, Lemma F, fallback (all kinds)')
        if not r['b4']: F('FAIL', 'fact 3: covered by none of the five, nor by B4w-end (b′)')
    pc = r['pair']
    if 's2 False' in r['s123'] and r['oex'] and pc.get('nLE') != 1:
        F('FAIL', 'fact 4: (s2) fails with a valid O but #exposed 3-good leaders with {b_x,c_x} ⊆ Q = %s' % pc.get('nLE'))
    if r.get('fall_proof_fail'): F('PROOF', 'one4_fall.falls: completion not EFX0')
    if r['a4s_fail']: F('PROOF', 'one4_a4s: certified owner, completion not EFX0')
    if r['lf'] and 'FAILS' in r['lf'] and r['lf'] not in ('F-a fails', 'F-b fails', 'F-c fails', 'F-d fails'):
        F('PROOF', 'one4_fall_f1.lemma_f: ' + r['lf'])
    if r['ls'] == 'PROOF FAILS': F('PROOF', 'one4_shared.lemma_s: PROOF FAILS')
    if r['lp_viol'][0]: F('PROOF', "one4_lemma_p: omega' > omega - 1")
    if r['lp_viol'][1]: F('PROOF', 'one4_lemma_p: FALLBACK VIOLATION at omega = 1')
    for s in r['sp_viol']: F('PROOF', 'one4_shared_plus: ' + s)
    if r['cP'] and r['t0'] != 1: F('NEW', 'Corollary P used with #T0 != 1')
    if r['t0'] is not None:
        if r['t0'] != 1: F('NEW', '#T0 = %d' % r['t0'])
        if r['rq'] > 2: F('NEW', 'rho(q) = %s' % ('inf' if r['rq'] == DF.INF else r['rq']))
        if r['rq'] < 1: F('NEW', 'rho(q) = 0 (q not exposed)')
        if r['ds'] > 2: F('NEW', 'deficit = %d' % r['ds'])
    for k, v in keys(r).items():
        if v is not None and v not in BASELINE[k]: F('NEW', '%s %s not seen at n <= 5' % (k, v))
    return out


# ---------------------------------------------------------------------------------------------------- workers
def enc_types(sets, doms):
    return [[('%d %s 1\n%s' % (len(S), ' '.join(map(str, S)), ' '.join(str(t[g]) for g in S))) for t in dom]
            for S, dom in zip(sets, doms)]


def core_job(task):
    idx, m, sets, P, seed, validate = task
    t0 = time.time()
    doms = check4.core_domains(sets, m, False)
    et = enc_types(sets, doms)
    head = '%d %d\n' % (len(sets), m)
    rng = random.Random(seed * 1000003 + idx)
    tot = 1
    for dm in doms: tot *= len(dm)
    P = min(P, tot)
    seen = set(); tys = []
    while len(tys) < P:
        ty = tuple(rng.randrange(len(dm)) for dm in doms)
        if ty not in seen: seen.add(ty); tys.append(ty)
    inps = [head + '\n'.join(et[i][t] for i, t in enumerate(ty)) + '\n' for ty in tys]
    out, err = c4(''.join(inps), 2)
    fails, viol, ident, other = stage1_totals(out, err, P)
    res = dict(idx=idx, m=m, P=P, viol=viol, other=other[:5], nother=len(other), recs=[], hits=[], val=None, knew=0,
               c4y_mismatch=0, unshown=0, s1_ident_fail=int(not ident), runs_by_class=collections.Counter())
    hit = [i for i in range(P) if fails[i] > 0]
    res['nfail'] = len(hit)
    if hit:
        kc, raw, c4y, knew, oth = stage2([inps[i] for i in hit])
        res['knew'] += knew; res['nother'] += len(oth); res['other'] += oth[:5]
        for j, i in enumerate(hit):
            shown = sum(raw[j].values())
            res['unshown'] += fails[i] - shown          # failing runs in classes no -K prints
            if shown > fails[i] or any(raw[j][K] > c4y[j][c] for c, K in CLSNAME.items()): res['c4y_mismatch'] += 1
            vals = [[doms[a][t][g] for g in sets[a]] for a, t in enumerate(tys[i])]
            res['hits'].append(dict(types=list(tys[i]), vals=vals, fails=fails[i], kcase=[l for _, l in kc[j]]))
            for cls, l in kc[j]:
                res['runs_by_class'][cls] += 1
                res['recs'].append(analyse_line(cls, l))
    if validate:      # stage 2 on every profile of the core: no KCASE line outside the stage-1 profiles
        kc, raw, c4y, knew, oth = stage2(inps)
        allk = {(i, l) for i in range(P) for _, l in kc[i]}
        hk = {(i, l) for i in hit for _, l in kc[i]}
        res['val'] = dict(profiles=P, kcase=len(allk), outside=len(allk - hk), knew=knew)
    res['time'] = time.time() - t0
    return res


def full_job(c):
    recs = [analyse_line(cls, l) for cls, l in QF.runs(c, ['-Q'])]
    return dict(idx=c.get('idx'), m=c['m'], recs=recs)


# ---------------------------------------------------------------------------------------------------- report
def report(recs, pr):
    N = len(recs)
    T = lambda f: collections.Counter(f(r) for r in recs)
    def table(title, cnt):
        pr('  ' + title)
        for k, v in sorted(cnt.items(), key=lambda kv: (str(kv[0]))): pr('    %s %d' % (k, v))
    pr('uncovered q-first runs analysed: %d' % N)
    table('runs by class (one4_qfirst.runs class, q first):', T(lambda r: (r['cls'], 'q first' if r['qfirst'] else 'q NOT first')))
    table('omega:', T(lambda r: r['w']))
    pr('')
    pr('FACT 1. B4w-end (b′) or a fall with owner k (one4_fall.job):')
    table('(B4w-end, fall) per run:', T(lambda r: keys(r)['fall']))
    pr('  covered by B4w-end or the fall with owner k: %d of %d;  by B4w-end or some fall: %d' % (
        sum(r['b4'] or r['fk'] for r in recs), N, sum(r['b4'] or r['fo'] for r in recs)))
    pr('  FACT 1 FAILURES: %d' % sum(not (r['b4'] or r['fk']) for r in recs))
    pr('')
    pr('FACT 2. Lemma D (one4_deficit.deficit):')
    table('(rho(q), #T0, beta, deficit, bound) per run (rho 99 = inf):', T(lambda r: keys(r)['deficit']))
    ok = [r for r in recs if r['ds'] is not None]
    pr('  deficit <= bound: %d of %d;  VIOLATIONS: %d' % (sum(r['ds'] <= r['bound'] for r in ok), N, sum(r['ds'] > r['bound'] for r in ok)))
    pr('  #T0 = 1: %d;  rho(q) <= 2: %d;  deficit <= 2: %d;  all three: %d  (of %d)' % (
        sum(r['t0'] == 1 for r in ok), sum(r['rq'] <= 2 for r in ok), sum(r['ds'] <= 2 for r in ok),
        sum(r['t0'] == 1 and r['rq'] <= 2 and r['ds'] <= 2 for r in ok), N))
    pr('')
    pr('FACT 3. The case split (B4w-end (s2) | Corollary P | Corollary S+ | Lemma F | two-junk fallback):')
    table('covering set per run:', T(lambda r: cover(r) or ('NONE',)))
    pr('  runs covered by none: %d' % sum(not cover(r) for r in recs))
    table('  of these, (s123, Lemma F verdict, B4w-end (b′) count holds, count holds with O ⊆ J):',
          T(lambda r: ukey(r)) - collections.Counter({None: N}))
    pr('  covered by none of the five nor by B4w-end (b′) (count form, O ⊆ R_q ∩ (J ∪ B_t)): %d' % sum(
        not cover(r) and not r['b4'] for r in recs))
    pr('  runs covered only by the fallback, at omega >= 2: %d (omega = 1: %d)' % (
        sum(cover(r) == ('fallback',) and r['w'] >= 2 for r in recs), sum(cover(r) == ('fallback',) and r['w'] == 1 for r in recs)))
    table('(s1, s2, s3) of one4_b4w_end_s123 x fallback:', T(lambda r: (r['s123'], 'fallback holds' if r['fb'] else 'fallback fails')))
    table('(class of §25, Lemma F verdict):', T(lambda r: keys(r)['lemma F']))
    table('(class of §25, Lemma S verdict):', T(lambda r: (r['cl25'], r['ls'])))
    pr('  Corollary S+ hypotheses hold: %d;  F2 structure: %d;  class F2 (Lemma S holds, no B4w-end): %d' % (
        sum(r['cSp'] for r in recs), sum(r['f2'] for r in recs), sum(r['ls'] == 'holds' and not r['b4'] for r in recs)))
    pr('  Corollary P (omega = 1, two-good valid O): %d, of which #T0 != 1: %d' % (
        sum(r['cP'] for r in recs), sum(r['cP'] and r['t0'] != 1 for r in recs)))
    pr('')
    pr('FACT 4. (s2) fails and some O ⊆ Q = R_q ∩ J beats a_q: exactly one exposed 3-good leader x has {b_x, c_x} ⊆ Q')
    s2f = [r for r in recs if 's2 False' in r['s123'] and r['oex']]
    pr('  runs with (s2) failing and a valid O: %d' % len(s2f))
    table('(#exposed 3-good leaders, #3-good leaders, #exposed agents of any kind) with the pair in Q:',
          collections.Counter((r['pair']['nLE'], r['pair']['nL'], r['pair']['nAE']) for r in s2f))
    pr('  FACT 4 FAILURES (#exposed 3-good leaders != 1): %d' % sum(r['pair']['nLE'] != 1 for r in s2f))
    table('the §30 table: (beta, |Q|, Y_r ∈ R_q, omega, two-good valid O, the leader is r) -> covering set:',
          collections.Counter((r['beta'], r['pair']['Q'], r['pair']['Yr_in_Rq'], r['w'], r['pair']['two'], r['pair']['x_is_r'], cover(r)) for r in s2f))
    pr('')
    pr('PROOF-FAILURE CHECKS (raw_efx0 confirmations and identities in the scripts):')
    for name, f in (('one4_fall.falls raised PROOF FAILS', lambda r: r.get('fall_proof_fail', False)),
                    ('one4_a4s: certified owner, completion not EFX0', lambda r: r['a4s_fail']),
                    ('one4_fall_f1.lemma_f PROOF/ACCOUNTING FAILS', lambda r: bool(r['lf']) and r['lf'] not in ('holds', 'F-a fails', 'F-b fails', 'F-c fails', 'F-d fails')),
                    ('one4_shared.lemma_s PROOF FAILS', lambda r: r['ls'] == 'PROOF FAILS'),
                    ("one4_lemma_p omega' > omega - 1", lambda r: r['lp_viol'][0] > 0),
                    ('one4_lemma_p FALLBACK VIOLATION', lambda r: r['lp_viol'][1] > 0),
                    ('one4_shared_plus violations', lambda r: bool(r['sp_viol'])),
                    ('exceptions raised by a check', lambda r: bool(r['errs']))):
        pr('  %s: %d' % (name, sum(map(f, recs))))
    pr('  Lemma F holds (raw_efx0 confirmed): %d;  falls with a certified owner: %d runs' % (
        sum(r['cF'] for r in recs), sum(r['fo'] for r in recs)))
    pr('')
    pr('FAILURES AND NEW STRUCTURE (FACT 5: against the n <= 5 baseline), with the smallest KCASE line of each:')
    fl = collections.defaultdict(list)
    for r in recs:
        for kind, name in flags(r): fl[(kind, name)].append(r)
    if not fl: pr('  none')
    for (kind, name), rs in sorted(fl.items()):
        sm = min(rs, key=lambda r: (len(r['l']), r['l']))
        pr('  [%s] %s: %d run(s)' % (kind, name, len(rs)))
        pr('      smallest: ' + sm['l'])
        if sm['errs']: pr('      errors: ' + ' | '.join(sm['errs']))
    return fl


def details(recs, pr):
    """the breakdowns behind the flagged classes (--reanalyse)"""
    sm = lambda rs: min(rs, key=lambda r: (len(r['l']), r['l']))['l'] if rs else '-'
    C = collections.Counter
    nop = lambda r: tuple(x for x in cover(r) if x != 'Corollary P')
    A_ = [r for r in recs if r['cP'] and r['t0'] != 1]
    pr('(a) runs meeting the Corollary P test (omega = 1, two-good valid O) with #T0 != 1 (Corollary P needs #T0 = 1): '
       '%d; their covering sets without Corollary P: %s' % (len(A_), dict(C(nop(r) for r in A_))))
    T2 = [r for r in recs if r['t0'] != 1]
    pr('(b) runs with #T0 != 1: %d; (rho(q), beta, deficit, omega): %s; covered without Corollary P: %d' % (
        len(T2), dict(C((r['rq'], r['beta'], r['ds'], r['w']) for r in T2)), sum(bool(nop(r)) for r in T2)))
    D_ = [r for r in recs if r['s123'].startswith('s1 False')]
    pr("(c) runs where (s1') fails (s123 'B4w-end (s2)' is then not the count lemma of §20): %d; #T0 = 2 in %d; "
       "B4w-end (b') count holds %d (with O ⊆ J %d); fall with owner k %d" % (len(D_), sum(r['t0'] == 2 for r in D_),
        sum(r['b4'] for r in D_), sum(r['b4J'] for r in D_), sum(r['fk'] for r in D_)))
    H = [r for r in recs if r['s123'] == 's1 True s2 True s3 True']
    pr("(d) runs with (s1), (s2), (s3) all true: %d; of these B4w-end (b') count fails: %d" % (len(H), sum(not r['b4'] for r in H)))
    U = [r for r in recs if not cover(r)]
    pr("(e) runs covered by none of the five: %d; (B4w-end (b'), fall with owner k, |Q|, omega, Lemma F): %s" % (
        len(U), dict(C((r['b4'], r['fk'], r['pair'].get('Q'), r['w'], r['lf']) for r in U))))
    U2 = [r for r in U if not r['b4']]
    pr("    of these without B4w-end (b'): %d runs, %d profiles, %d cores; (beta, |Q|, Y_r in R_q, omega, leader is r, "
       "deficit tuple, Lemma S): %s" % (len(U2), len({r['l'].split(' order=')[0] for r in U2}), len({r['l'].split(' vals=')[0] for r in U2}),
        dict(C((r['beta'], r['pair']['Q'], r['pair']['Yr_in_Rq'], r['w'], r['pair']['x_is_r'],
                (r['rq'], r['t0'], r['beta'], r['ds'], r['bound']), r['ls']) for r in U2))))
    pr('    smallest: ' + sm(U2))
    F2 = [r for r in recs if 'class F2 run without the F2 structure' in r['sp_viol']]
    pr('(f) class F2 runs (Lemma S holds, no B4w-end) without the F2 structure of §31 (|Q| = 3, one pair in every valid '
       'O): %d; (|Q|, omega, beta, S+ hypotheses, Lemma S, covering set): %s' % (
        len(F2), dict(C((r['pair']['Q'], r['w'], r['beta'], r['cSp'], r['ls'], cover(r)) for r in F2))))
    G = [r for r in recs if cover(r) == ('fallback',) and r['w'] >= 2]
    pr('(g) runs covered only by the fallback at omega >= 2: %d; (beta, |Q|, omega, leader is r): %s' % (
        len(G), dict(C((r['beta'], r['pair']['Q'], r['w'], r['pair']['x_is_r']) for r in G))))
    pr('    smallest at omega = 3: ' + sm([r for r in G if r['w'] == 3]))
    pr('    smallest with beta = 1: ' + sm([r for r in G if r['beta'] == 1]))
    X = [r for r in recs if 's2 False' in r['s123'] and r['oex'] and r['beta'] == 0 and not r['pair'].get('x_is_r')]
    pr('(h) (s2) fails with a valid O, beta = 0, and the leader whose pair lies in Q is not r (always r at n <= 5): %d' % len(X))
    pr('    smallest: ' + sm(X))


def main():
    args = sys.argv[1:]
    opt = lambda k, d: next((a.split('=', 1)[1] for a in args if a.startswith('--' + k + '=')), d)
    jobs = int(opt('jobs', 3))
    c4check_run.build()
    from multiprocessing import Pool
    t0 = time.time()
    rea = opt('reanalyse', None)
    if rea:       # re-run the checks on the KCASE lines saved by --inputs (no c4check), with the breakdowns of details()
        pr = lambda s: print(s, flush=True)
        d = json.load(gzip.open(rea, 'rt'))
        lines = [l for c in d['cores'] for h in c['hits'] for l in h['kcase']]
        with Pool(jobs) as pool:
            recs = pool.starmap(analyse_line, [('q frozen, no chain to r', l) for l in lines], chunksize=50)
        pr('$ python3 k4/one4_n6_sample.py ' + ' '.join(args))
        pr('re-analysed %d saved KCASE lines (%d cores, %d profiles in %s; every saved line is of class "q frozen, no chain '
           'to r", as the run found)' % (len(recs), len(d['cores']), sum(c['profiles'] for c in d['cores']), os.path.basename(rea)))
        details(recs, pr)
        return
    full = opt('full', None)
    if full:      # exhaustive, every KCASE line of one4_qfirst.runs (n <= 5 baseline)
        pr = lambda s: print(s, flush=True)
        pr('$ python3 k4/one4_n6_sample.py ' + ' '.join(args))
        cs = [c for c in json.load(gzip.open(full, 'rt'))['cores'] if sum(len(s) == 4 for s in c['sets']) == 1]
        recs = []
        with Pool(jobs) as pool:
            for o in pool.imap_unordered(full_job, cs, chunksize=2): recs += o['recs']
        pr('cores: %d (%s)' % (len(cs), full))
        report(recs, pr)
        pr('key sets seen (for BASELINE):')
        for k in BASELINE: pr('  %s: %r' % (k, sorted({keys(r)[k] for r in recs} - {None}, key=str)))
        pr('time %.0fs' % (time.time() - t0))
        return
    P = int(opt('profiles', 2500)); ncores = int(opt('cores', 0)); vev = int(opt('validate-every', 97))
    logp = opt('log', os.path.join(ROOT, 'results', 'k4_one4_n6_sample.log'))
    inpp = opt('inputs', os.path.join(ROOT, 'results', 'k4_one4_n6_sample_inputs.json.gz'))
    allc = [c for c in json.load(gzip.open(CERTS6, 'rt'))['cores'] if sum(len(s) == 4 for s in c['sets']) == 1]
    cs = sorted(random.Random(SEED).sample(allc, ncores), key=lambda c: c['idx']) if ncores else allc
    order_ = list(range(len(cs))); random.Random(SEED + 1).shuffle(order_)        # mixes m across the workers' queue
    tasks = [(cs[i]['idx'], cs[i]['m'], cs[i]['sets'], P, SEED, cs[i]['idx'] % vev == 0) for i in order_]
    lines_out = []
    pr = lambda s: (lines_out.append(s), print(s, flush=True))
    pr('$ python3 k4/one4_n6_sample.py ' + ' '.join(args))
    pr('seed %d; cores of %s with one 4-good agent: %d, sampled %d; profiles per core %d (distinct, uniform over the '
       'product of check4.core_domains); %d workers' % (SEED, os.path.relpath(CERTS6, ROOT), len(allc), len(cs), P, jobs))
    pr('c4check: %s %s -K<K> -KL100000 -Q (one4_qfirst.runs); stage 1 -K2 on every profile, stage 2 K = 1..5 on the '
       'profiles with fails > 0; every core with idx %% %d == 0 also runs stage 2 on all its profiles' % (os.path.basename(O.BIN), ' '.join(FLAGS), vev))
    res = []; done = 0; nrec = 0
    with Pool(jobs) as pool:
        for o in pool.imap_unordered(core_job, tasks, chunksize=2):
            res.append(o); done += 1; nrec += len(o['recs'])
            if done % 1000 == 0:
                print('  ... %d cores, %d runs, %.0fs' % (done, nrec, time.time() - t0), flush=True)
    recs = [r for o in res for r in o['recs']]
    nprof = sum(o['P'] for o in res); nfail = sum(o['nfail'] for o in res)
    pr('')
    pr('SAMPLE: %d cores, %d profiles; profiles with an uncovered q-first run (fails > 0): %d (1 in %.0f); '
       'cores with one: %d' % (len(res), nprof, nfail, nprof / max(nfail, 1), sum(o['nfail'] > 0 for o in res)))
    mc = collections.Counter(o['m'] for o in res); mh = collections.Counter(o['m'] for o in res if o['nfail'])
    mr = collections.Counter(o['m'] for o in res for r in o['recs'])
    pr('  by m: (m, cores, cores with a hit, uncovered runs): ' + ', '.join('(%d, %d, %d, %d)' % (m, mc[m], mh[m], mr[m]) for m in sorted(mc)))
    hpc = collections.Counter(min(len(o['recs']), 20) for o in res if o['recs'])
    pr('  uncovered runs per hit core (20 = 20 or more): ' + ', '.join('%d: %d' % kv for kv in sorted(hpc.items())))
    pr('  distinct uncovered q-first runs (KCASE lines, deduplicated as in one4_qfirst.runs): %d' % len(recs))
    pr('c4check consistency: -X violation counters (*VIOL*) summed over all profiles: %d; stderr lines of other kinds: %d; '
       'KNEW lines: %d' % (sum(o['viol'] for o in res), sum(o['nother'] for o in res), sum(o['knew'] for o in res)))
    for l in [x for o in res for x in o['other']][:5]: pr('    OTHER ' + l[:300])
    pr('  stage 1: cores where fails != (omega >= 1) - proved_with_Aplus_any_owner, or C4Y non-proved - fails != '
       'proved_ext - proved: %d;  stage 2: profiles with more raw KCASE lines than fails, or than C4Y runs of the class: %d' % (
        sum(o['s1_ident_fail'] for o in res), sum(o['c4y_mismatch'] for o in res)))
    pr('  failing q-first runs (raw, before deduplication) in classes no -K prints (fails - raw KCASE lines): %d' % sum(o['unshown'] for o in res))
    val = [o['val'] for o in res if o['val']]
    pr('  validation (stage 2 on every profile of %d cores, %d profiles): KCASE lines %d, outside stage-1 profiles %d, '
       'KNEW %d' % (len(val), sum(v['profiles'] for v in val), sum(v['kcase'] for v in val), sum(v['outside'] for v in val),
                    sum(v['knew'] for v in val)))
    pr('')
    fl = report(recs, pr)
    pr('')
    pr('time %.0fs (c4check and checks, %d workers)' % (time.time() - t0, jobs))
    with open(logp, 'w') as fh: fh.write('\n'.join(lines_out) + '\n')
    with gzip.open(inpp, 'wt') as fh:
        json.dump(dict(script='k4/one4_n6_sample.py', args=args, seed=SEED, certs=os.path.relpath(CERTS6, ROOT),
                       profiles_per_core=P, c4check_flags=FLAGS + ['-K<K>', '-KL100000', '-Q'],
                       rng='random.Random(seed * 1000003 + idx); per profile one randrange(len(domain_i)) per agent in '
                           'agent order (domains = k4/check4.core_domains(sets, m, False)), redrawn if already drawn',
                       cores=[dict(idx=o['idx'], m=o['m'], profiles=o['P'], fail_profiles=o['nfail'], hits=o['hits'])
                              for o in sorted(res, key=lambda o: o['idx'])]), fh)
    print('wrote', logp, 'and', inpp)


if __name__ == '__main__':
    main()
