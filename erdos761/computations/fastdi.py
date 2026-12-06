import sys, time
from pysat.solvers import Cadical153
def find_cycle(n, out, members):
    # iterative DFS for a directed cycle inside 'members'; returns list of vertices or None
    color={v:0 for v in members}
    for s in members:
        if color[s]: continue
        stack=[(s,iter(out[s]))]; color[s]=1; path=[s]; pos={s:0}
        while stack:
            v,it=stack[-1]
            nxt=None
            for w in it:
                if w in color:
                    if color[w]==1: return path[pos[w]:]
                    if color[w]==0: nxt=w; break
            if nxt is None:
                color[v]=2; stack.pop(); path.pop(); del pos[v]
            else:
                color[nxt]=1; pos[nxt]=len(path); path.append(nxt); stack.append((nxt,iter(out[nxt])))
    return None
def dicolour(n, arcs, k):
    out=[[] for _ in range(n)]
    for a,b in arcs: out[a].append(b)
    S=Cadical153(); X=lambda v,c: v*k+c+1
    for v in range(n):
        S.add_clause([X(v,c) for c in range(k)])
        for c in range(k):
            for c2 in range(c+1,k): S.add_clause([-X(v,c),-X(v,c2)])
    while True:
        if not S.solve(): return None
        m=set(l for l in S.get_model() if l>0)
        col=[next(c for c in range(k) if X(v,c) in m) for v in range(n)]
        cut=False
        for c in range(k):
            mem=set(v for v in range(n) if col[v]==c)
            cyc=find_cycle(n,out,mem)
            if cyc:
                cut=True
                for cc in range(k): S.add_clause([-X(v,cc) for v in cyc])
        if not cut: return col
def polish(n,arcs,nbr,col,k):
    out=[[] for _ in range(n)]
    for a,b in arcs: out[a].append(b)
    col=col[:]
    improved=True
    while improved:
        improved=False
        for v in range(n):
            cur=sum(1 for u in nbr[v] if col[u]==col[v])
            best=None
            for c in range(k):
                if c==col[v]: continue
                cnt=sum(1 for u in nbr[v] if col[u]==c)
                if cnt<cur and (best is None or cnt<best[1]):
                    mem=set(u for u in range(n) if col[u]==c); mem.add(v)
                    if find_cycle(n,out,mem) is None: best=(c,cnt)
            if best: col[v]=best[0]; improved=True
    return col
def search(n, E, k=2, maxit=10**7, log_every=0):
    m=len(E); eid={}
    for t,(a,b) in enumerate(E): eid[(a,b)]=(t+1,True); eid[(b,a)]=(t+1,False)
    nbr=[[] for _ in range(n)]
    for a,b in E: nbr[a].append(b); nbr[b].append(a)
    M=Cadical153(); top=[m]
    def new():
        top[0]+=1; return top[0]
    M.add_clause([1])   # reversal symmetry
    t0=time.time()
    for it in range(maxit):
        if not M.solve(): return ('NONE: every orientation is k-dicolourable', it, time.time()-t0)
        mod=M.get_model()
        val=lambda t: (mod[t-1]>0) if t-1<len(mod) else True
        arcs=[(a,b) if val(t+1) else (b,a) for t,(a,b) in enumerate(E)]
        col=dicolour(n,arcs,k)
        if col is None: return ('FOUND orientation with no k-dicolouring', it, time.time()-t0, arcs)
        col=polish(n,arcs,nbr,col,k)
        W=[new() for _ in range(n)]
        M.add_clause(W)
        for v in range(n):
            opts=[]
            for u in nbr[v]:
                if col[u]==col[v]:
                    t,fw=eid[(v,u)]; lit=t if fw else -t
                    a=new(); M.add_clause([-a,W[u]]); M.add_clause([-a,lit]); opts.append(a)
            M.add_clause([-W[v]]+opts)
        if log_every and it%log_every==0: print('  it',it,round(time.time()-t0),flush=True)
    return ('maxit',)
def mycielski_r(n0,edges0,r):
    idx=lambda u,i:i*n0+u
    E=set()
    for (a,b) in edges0:
        E.add((idx(a,0),idx(b,0)))
        for i in range(r-1):
            E.add((idx(a,i),idx(b,i+1))); E.add((idx(b,i),idx(a,i+1)))
    z=r*n0
    for u in range(n0): E.add((idx(u,r-1),z))
    return z+1, sorted(tuple(sorted(e)) for e in E)
def K(n): return [(a,b) for a in range(n) for b in range(a+1,n)]
C5=[(i,(i+1)%5) for i in range(5)]
if __name__=='__main__':
    print('K6 k2 (expect NONE):',search(6,K(6))[:3])
    print('K7 k2 (expect FOUND):',search(7,K(7))[:3])
    n,E=mycielski_r(*mycielski_r(5,C5,2),2); print('M2M2C5 (expect NONE):',search(n,E)[:3])
    print('K11 k3 (expect FOUND):',search(11,K(11),k=3)[:3])
    n1,E1=mycielski_r(5,C5,3); n,E=mycielski_r(n1,E1,2); print('M2M3C5 33v (z3: NONE in 773s):',search(n,E)[:3],flush=True)
