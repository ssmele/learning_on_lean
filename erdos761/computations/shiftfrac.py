import itertools, sys
from scipy.optimize import linprog
def shift(n,r):
    V=list(itertools.combinations(range(n),r)); idx={v:i for i,v in enumerate(V)}
    E=[(idx[a],idx[a[1:]+(l,)]) for a in V for l in range(a[-1]+1,n)]
    return len(V),E
def mis(n,E):
    nb=[set() for _ in range(n)]
    for a,b in E: nb[a].add(b); nb[b].add(a)
    out=[]
    def bk(R,P,X):  # maximal independent sets = maximal cliques in complement
        if not P and not X: out.append(R); return
        u=max(P|X,key=lambda w:len(P-nb[w])) if P|X else None
        for v in list(P-(set(range(n))-nb[u]-{u}) if u is not None else P):
            nonadj=set(range(n))-nb[v]-{v}
            bk(R|{v},P&nonadj,X&nonadj); P=P-{v}; X=X|{v}
    bk(set(),set(range(n)),set())
    return out
def fchi(n,E):
    S=mis(n,E)
    # min sum x_S s.t. each vertex covered >=1
    A=[[-1 if v in s else 0 for s in S] for v in range(n)]
    r=linprog([1]*len(S),A_ub=A,b_ub=[-1]*n,bounds=(0,None),method='highs')
    return r.fun,len(S)
def oddgirth(n,E):
    nb=[[] for _ in range(n)]
    for a,b in E: nb[a].append(b); nb[b].append(a)
    best=10**9
    for s in range(n):
        dist={s:0};q=[s]
        for v in q:
            for w in nb[v]:
                if w not in dist: dist[w]=dist[v]+1;q.append(w)
                elif dist[w]==dist[v]: best=min(best,2*dist[v]+1)
    return best
if __name__=="__main__":
 for r,ns in [(2,[5,6,7,8,9]),(3,[6,7,8,9]),(4,[8,9,10])]:
  for n in ns:
    N,E=shift(n,r)
    f,cnt=fchi(N,E) if N<=90 else (None,0)
    print(f'S({n},{r}) v={N} oddgirth={oddgirth(N,E)} chi_f={f if f is None else round(f,4)} (#MIS {cnt})',flush=True)
