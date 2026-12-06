import sys, time, random
from pysat.solvers import Cadical153
from fastdi import find_cycle, dicolour, mycielski_r, K, C5
def polish(n,out,nbr,col,k,order):
    col=col[:]; improved=True
    while improved:
        improved=False
        for v in order:
            cur=sum(1 for u in nbr[v] if col[u]==col[v]); best=None
            for c in range(k):
                if c==col[v]: continue
                cnt=sum(1 for u in nbr[v] if col[u]==c)
                if cnt<cur and (best is None or cnt<best[1]):
                    mem=set(u for u in range(n) if col[u]==c); mem.add(v)
                    if find_cycle(n,out,mem) is None: best=(c,cnt)
            if best: col[v]=best[0]; improved=True
    return col
def search(n,E,k=2,autos=(),extra=4,log=200,name=''):
    m=len(E); eid={}
    for t,(a,b) in enumerate(E): eid[(a,b)]=(t+1,True); eid[(b,a)]=(t+1,False)
    nbr=[[] for _ in range(n)]
    for a,b in E: nbr[a].append(b); nbr[b].append(a)
    M=Cadical153(); top=[m]
    def new():
        top[0]+=1; return top[0]
    M.add_clause([1])
    seen=set(); rnd=random.Random(0); t0=time.time(); ncons=0
    def add(col):
        nonlocal ncons
        key=tuple(col)
        # canonical up to colour permutation for k=2
        if k==2 and key[0]==1: key=tuple(1-c for c in key)
        if key in seen: return
        seen.add(key); ncons+=1
        W=[new() for _ in range(n)]; M.add_clause(W)
        for v in range(n):
            opts=[]
            for u in nbr[v]:
                if col[u]==col[v]:
                    t,fw=eid[(v,u)]; lit=t if fw else -t
                    a=new(); M.add_clause([-a,W[u]]); M.add_clause([-a,lit]); opts.append(a)
            M.add_clause([-W[v]]+opts)
    it=0
    while True:
        if not M.solve(): return ('NONE: every orientation is k-dicolourable',it,time.time()-t0,ncons)
        mod=M.get_model(); val=lambda t:(mod[t-1]>0) if t-1<len(mod) else True
        arcs=[(a,b) if val(t+1) else (b,a) for t,(a,b) in enumerate(E)]
        col=dicolour(n,arcs,k)
        if col is None: return ('FOUND orientation with no k-dicolouring',it,time.time()-t0,arcs)
        out=[[] for _ in range(n)]
        for a,b in arcs: out[a].append(b)
        cols=[polish(n,out,nbr,col,k,list(range(n)))]
        for _ in range(extra):
            o=list(range(n)); rnd.shuffle(o); cols.append(polish(n,out,nbr,col,k,o))
        for c0 in cols:
            for pi in autos:
                add([c0[pi[v]] for v in range(n)])
        it+=1
        if log and it%log==0: print(f'  {name} round {it} constraints {ncons} {time.time()-t0:.0f}s',flush=True)
def tower_autos(r_list, base_n=5, base_autos=None):
    if base_autos is None:
        base_autos=[[(s*v+t)%5 for v in range(5)] for s in (1,4) for t in range(5)]
    n=base_n; autos=base_autos
    for r in r_list:
        newautos=[]
        for pi in autos:
            p=[0]*(r*n+1)
            for i in range(r):
                for u in range(n): p[i*n+u]=i*n+pi[u]
            p[r*n]=r*n; newautos.append(p)
        n=r*n+1; autos=newautos
    return autos
if __name__=='__main__':
    name=sys.argv[1]
    def tower(rs):
        n,E=5,C5
        for r in rs: n,E=mycielski_r(n,E,r)
        return n,E,tower_autos(rs)
    import itertools
    def kn_autos(nb,rs):
        # use a few cyclic symmetries of K_nb (rotations) lifted
        base=[[(v+t)%nb for v in range(nb)] for t in range(nb)]
        return tower_autos(rs,base_n=nb,base_autos=base)
    if name.startswith('tower'):
        rs=[int(x) for x in name.split('_')[1:]]; n,E,A=tower(rs); k=2
    elif name=='M2K10':
        n,E=mycielski_r(10,K(10),2); A=kn_autos(10,[2]); k=3
    elif name=='M2M2K7':
        n,E=mycielski_r(*mycielski_r(7,K(7),2),2); A=kn_autos(7,[2,2]); k=3
    # validate automorphisms
    Es=set(E)
    for p in A:
        assert sorted(p)==list(range(n))
        assert all(tuple(sorted((p[a],p[b]))) in Es for a,b in E), 'bad automorphism'
    t=time.time(); r=search(n,E,k=k,autos=A,name=name)
    print(f'RESULT2 {name} n={n} m={len(E)} k={k}: {r[0]} rounds={r[1]} {time.time()-t:.1f}s',flush=True)
    if r[0].startswith('FOUND'): print('ARCS',name,r[3],flush=True)
