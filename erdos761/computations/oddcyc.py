import itertools
from shiftfrac import shift
def on_short_odd(n,s):
    N,E=shift(n,s); nb=[[] for _ in range(N)]
    for a,b in E: nb[a].append(b); nb[b].append(a)
    L=2*s+1; bad=0
    for x in range(N):
        # odd closed walk of length L through x that is a cycle: BFS layered search for shortest odd cycle through x
        # shortest odd closed walk through x of length <= L implies an odd cycle of length <= L through... check exact cycle via DFS
        found=False
        def dfs(v,path,depth):
            nonlocal found
            if found: return
            if depth==L:
                if x in nb[v]: found=True
                return
            for w in nb[v]:
                if w not in path:
                    path.add(w); dfs(w,path,depth+1); path.discard(w)
                    if found: return
        dfs(x,{x},1)
        if not found: bad+=1
    return N,bad
for s,ns in [(2,[5,6,7,8]),(3,[7,8,9]),(4,[9,10])]:
    for n in ns: print(f'S({n},{s}): vertices {on_short_odd(n,s)[0]}, not on a {2*s+1}-cycle: {on_short_odd(n,s)[1]}',flush=True)
