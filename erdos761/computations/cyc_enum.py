import itertools, sys
def check(L):
    m=L+1
    V=[(i,j) for i in range(m) for j in range(i+1,m)]
    def edges(x):
        out=[]
        for y in V:
            if x[1]==y[0]: out.append((y,(x[0],y[1])))
            elif y[1]==x[0]: out.append((y,(y[0],x[1])))
        return out
    nb={x:edges(x) for x in V}
    total=0; bad=[]
    def forest(pairs):
        par={}
        def f(a):
            while par.setdefault(a,a)!=a: a=par[a]
            return a
        for (a,b) in set(pairs):
            ra,rb=f(a),f(b)
            if ra==rb: return False
            par[ra]=rb
        return True
    # enumerate simple cycles of length exactly L, start = min vertex, second < last to dedupe direction
    for s in V:
        stack=[(s,[s],[])]
        while stack:
            x,path,outs=stack.pop()
            if len(path)==L:
                for (y,o) in nb[x]:
                    if y==s and path[1]<path[-1]:
                        total+=1
                        if forest(outs+[o]): bad.append((path,outs+[o]))
                continue
            for (y,o) in nb[x]:
                if y>s and y not in path:
                    stack.append((y,path+[y],outs+[o]))
    return total,bad
for L in range(3,9):
    total,bad=check(L)
    print('L',L,'cycles in S_L',total,'with forest outer-pair graph',len(bad),flush=True)
    if bad and L==8: print('example',bad[0])
