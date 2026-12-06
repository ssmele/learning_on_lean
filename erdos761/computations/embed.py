import sys, time, itertools
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
from fastdi import mycielski_r, K, C5
from shiftfrac import shift
def embeds(nH,EH,nG,EG,timeout=600):
    # injective map H->G sending edges to edges (subgraph, not nec. induced)
    adj=set(); 
    for a,b in EG: adj.add((a,b)); adj.add((b,a))
    x=lambda h,g: h*nG+g+1
    S=Cadical153(); top=nH*nG
    for h in range(nH):
        S.add_clause([x(h,g) for g in range(nG)])
        for g1 in range(nG):
            for g2 in range(g1+1,nG): S.add_clause([-x(h,g1),-x(h,g2)])
    for g in range(nG):
        for h1 in range(nH):
            for h2 in range(h1+1,nH): S.add_clause([-x(h1,g),-x(h2,g)])
    nbG=[[] for _ in range(nG)]
    for a,b in EG: nbG[a].append(b); nbG[b].append(a)
    for a,b in EH:
        for g in range(nG):
            S.add_clause([-x(a,g)]+[x(b,g2) for g2 in nbG[g]])
            S.add_clause([-x(b,g)]+[x(a,g2) for g2 in nbG[g]])
    return S.solve()
def tower(rs,base=(5,C5)):
    n,E=base
    for r in rs: n,E=mycielski_r(n,E,r)
    return n,E
if __name__=="__main__":
  tests=[('S(5,2)',shift(5,2),'M(C5) 11v',tower([2])),
       ('S(5,2)',shift(5,2),'M(M(C5)) 23v',tower([2,2])),
       ('S(6,2)',shift(6,2),'M(M(C5)) 23v',tower([2,2])),
       ('S(6,2)',shift(6,2),'M^3(C5) 47v',tower([2,2,2])),
       ('S(7,2)',shift(7,2),'M^3(C5) 47v',tower([2,2,2])),
       ('S(7,3)',shift(7,3),'M_3^2(C5) 49v... base',tower([3,3])),
       ('S(7,3)',shift(7,3),'M_3^3(C5) 148v',tower([3,3,3])),]
  for hn,(nH,EH),gn,(nG,EG) in tests:
    t=time.time(); r=embeds(nH,EH,nG,EG)
    print(f'{hn} (v={nH}) ⊆ {gn}? {r} ({time.time()-t:.1f}s)',flush=True)
