"""Exact owner test on the uncovered q-first runs (k4/one4.md §25; EVIDENCE).  For each uncovered q-first run (KCASE
lines of k4/one4_qfirst.py), is some owner o, free in P, valid by the exact form of Theorem 1′₄'s owner step: some
C ⊆ J with |C| <= S - cap(o) such that no agent j ≠ o other than the envy-free upgraded agents is threatened by
B_o ∪ (J ∖ C) with its base?  Tallied together with Theorem B₄ʷ-end (b′) (§19) and the fall of k (§24-§25).
    python3 k4/one4_owner_exact.py CERTS.json.gz"""
import sys, json, gzip, collections, itertools
sys.path.insert(0,'k4'); sys.path.insert(0,'k4/c4tools'); sys.path.insert(0,'k3')
import one4_fall as F, one4_other_rot as OR, one4_b4w_end as B
from one4_b4w_end import threatened
from one4_qfirst import runs
def owner_exact(l):
    """owners o free in P with some C ⊆ J, |C| <= S - cap(o), no non-upgraded j != o threatened by B_o ∪ (J∖C) with its base"""
    sets, vals, order, blocks, I, v, Y, upg, base, J, w = OR.state(l)
    n=I.n; q=next(i for i in range(n) if len(sets[i])==4)
    nd=[OR.needs(I,v,i,base[i],i in upg) for i in range(n)]; NA=set().union(*nd)
    fz={i for i in range(n) if len(base[i])==1 and next(iter(base[i])) in NA}
    cap={i:(0 if i in fz else max(0,2-len(base[i]))) for i in range(n)}; S=sum(cap.values())
    r=max((i for i in range(n) if i not in upg), key=lambda i: order.index(i))
    Jl=sorted(J); res=set()
    for o in range(n):
        if o in fz: continue
        room=S-cap[o]
        for c_ in range(min(room,len(Jl)),-1,-1):
            if any(not any(threatened(I,j,sorted(set(base[o])|(set(Jl)-set(C))),sorted(base[j])) for j in range(n) if j!=o and j not in upg)
                   for C in itertools.combinations(Jl,c_)):
                res.add('r' if o==r else ('q' if o==q else 'other')); break
    return res
def job(c):
    out=collections.Counter()
    for cls,l in runs(c,['-Q']):
        oe=owner_exact(l); b4=B.count_form(l)=='count holds'
        st,fs=F.falls(l); fk=any(isinstance(x[2],set) and 'k' in x[2] for x in fs)
        out[('owner r exact' if 'r' in oe else ('other owner exact' if oe else 'no owner in P'), 'b4w' if b4 else '-', 'fall k' if fk else '-')]+=1
    return out
if __name__=='__main__':
    import c4check_run; c4check_run.build()
    from multiprocessing import Pool
    f=sys.argv[1]
    cs=[c for c in json.load(gzip.open(f,'rt'))['cores'] if sum(len(s)==4 for s in c['sets'])==1]
    T=collections.Counter()
    with Pool(4) as p:
        for o in p.imap_unordered(job,cs): T.update(o)
    for k,c in sorted(T.items(), key=lambda t:-t[1]): print(c,k)
    print('total', sum(T.values()))
