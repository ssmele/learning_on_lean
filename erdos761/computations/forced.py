import itertools
from pysat.solvers import Cadical153
from fastdi import mycielski_r
def allowed(n,r):
    VH=list(itertools.combinations(range(1,n+2),r)); iH={v:i for i,v in enumerate(VH)}
    EH=[(iH[a],iH[a[1:]+(l,)]) for a in VH for l in range(a[-1]+1,n+2)]
    VG0=list(itertools.combinations(range(1,n+1),r)); i0={v:i for i,v in enumerate(VG0)}
    E0=[(i0[a],i0[a[1:]+(l,)]) for a in VG0 for l in range(a[-1]+1,n+1)]
    N0=len(VG0); nG,EG=mycielski_r(N0,E0,r)
    glev=lambda g: r if g==r*N0 else g//N0
    nb=[[] for _ in range(nG)]
    for a,b in EG: nb[a].append(b); nb[b].append(a)
    nH=len(VH); x=lambda h,g:h*nG+g+1; S=Cadical153(); top=[nH*nG]
    for h in range(nH):
        S.add_clause([x(h,g) for g in range(nG)])
        for g1 in range(nG):
            for g2 in range(g1+1,nG): S.add_clause([-x(h,g1),-x(h,g2)])
    for g in range(nG):
        for h1 in range(nH):
            for h2 in range(h1+1,nH): S.add_clause([-x(h1,g),-x(h2,g)])
    for a,b in EH:
        for g in range(nG):
            S.add_clause([-x(a,g)]+[x(b,g2) for g2 in nb[g]]); S.add_clause([-x(b,g)]+[x(a,g2) for g2 in nb[g]])
    # level indicator vars
    def lv(h,L):
        top[0]+=1; y=top[0]
        S.add_clause([-y]+[x(h,g) for g in range(nG) if glev(g)==L]); return y
    res={}
    for h,v in enumerate(VH):
        res[v]=[L for L in range(r+1) if S.solve(assumptions=[lv(h,L)])]
    return res
for n,r in [(6,2),(7,3),(8,3)]:
    res=allowed(n,r)
    print(f'--- r={r} n={n}: tuples with restricted levels (others: any)')
    for v,Ls in res.items():
        if len(Ls)<r+1: print('  ',v,Ls)
