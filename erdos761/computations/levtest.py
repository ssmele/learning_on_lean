import itertools, sys
from pysat.solvers import Cadical153
from fastdi import mycielski_r
def test(n,r,levelfn,show=False):
    VH=list(itertools.combinations(range(1,n+2),r)); iH={v:i for i,v in enumerate(VH)}
    EH=[(iH[a],iH[a[1:]+(l,)]) for a in VH for l in range(a[-1]+1,n+2)]
    VG0=list(itertools.combinations(range(1,n+1),r)); i0={v:i for i,v in enumerate(VG0)}
    E0=[(i0[a],i0[a[1:]+(l,)]) for a in VG0 for l in range(a[-1]+1,n+1)]
    N0=len(VG0); nG,EG=mycielski_r(N0,E0,r)
    glev=lambda g: r if g==r*N0 else g//N0
    nb=[[] for _ in range(nG)]
    for a,b in EG: nb[a].append(b); nb[b].append(a)
    x=lambda h,g:h*nG+g+1; S=Cadical153()
    for h,v in enumerate(VH):
        L=levelfn(v,n,r)
        S.add_clause([x(h,g) for g in range(nG) if glev(g)==L])
        for g in range(nG):
            if glev(g)!=L: S.add_clause([-x(h,g)])
    for g in range(nG):
        hs=[h for h,v in enumerate(VH) if levelfn(v,n,r)==glev(g)]
        for i in range(len(hs)):
            for j in range(i+1,len(hs)): S.add_clause([-x(hs[i],g),-x(hs[j],g)])
    for a,b in EH:
        for g in range(nG):
            S.add_clause([-x(a,g)]+[x(b,g2) for g2 in nb[g]]); S.add_clause([-x(b,g)]+[x(a,g2) for g2 in nb[g]])
    ok=S.solve()
    if ok and show:
        m=set(l for l in S.get_model() if l>0)
        for h,v in enumerate(VH):
            g=next(g for g in range(nG) if x(h,g) in m)
            if glev(g)>0: print('  ',v,'-> L',glev(g), 'z' if glev(g)==r else VG0[g%N0])
    return ok
top=lambda v,n,r: sum(1 for e in v if e>=n-r+2)
for r in [2,3,4]:
    for n in range(r+1,r+5):
        print(f'r={r} n={n}: level=|a∩top r| works? {test(n,r,top)}',flush=True)
