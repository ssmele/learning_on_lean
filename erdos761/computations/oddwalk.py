from shiftfrac import shift
from collections import deque
def local_odd(n,s):
    N,E=shift(n,s); nb=[[] for _ in range(N)]
    for a,b in E: nb[a].append(b); nb[b].append(a)
    worst=0; hist={}
    for x in range(N):
        # BFS in bipartite double cover: distance (x,0)->(x,1)
        dist={(x,0):0}; q=deque([(x,0)]); d=None
        while q:
            v,p=q.popleft()
            if (v,p)==(x,1): d=dist[(v,p)]; break
            for w in nb[v]:
                if (w,1-p) not in dist: dist[(w,1-p)]=dist[(v,p)]+1; q.append((w,1-p))
        hist[d]=hist.get(d,0)+1; worst=max(worst,d if d else 10**9)
    return N,worst,dict(sorted((k if k else 0,v) for k,v in hist.items()))
for s,ns in [(2,[5,6,8,10,12]),(3,[7,8,10,12]),(4,[9,10,12]),(5,[11,12])]:
    for n in ns:
        N,w,h=local_odd(n,s); print(f'S({n},{s}): max over vertices of shortest odd closed walk = {w} (2s+1 = {2*s+1}); histogram {h}',flush=True)
