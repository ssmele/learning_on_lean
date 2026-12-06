import subprocess, itertools, sys, os, random, tempfile
TMP=os.environ.get('JOBTMP','/tmp')
def z3(smt):
    p=subprocess.run(['z3','-in','-T:600'],input=smt,capture_output=True,text=True)
    return p.stdout
def parse_model(out):
    vals={}
    toks=out.replace('(',' ( ').replace(')',' ) ').split()
    i=0
    while i<len(toks):
        if toks[i]=='define-fun':
            name=toks[i+1]; j=i+2
            # skip () Type
            j+=2  # ( )
            typ=toks[j]; j+=1
            if toks[j]=='(':  # negative ints like (- 3)
                v=-int(toks[j+2]); 
            else: v=toks[j]
            vals[name]=v
        i+=1
    return vals
def two_dicolour(n,arcs,k=2):
    s=['(set-option :produce-models true)']
    for v in range(n):
        s.append(f'(declare-const c{v} Int)(assert (and (>= c{v} 0) (< c{v} {k})))(declare-const r{v} Int)')
    for (u,v) in arcs:
        s.append(f'(assert (=> (= c{u} c{v}) (< r{u} r{v})))')
    s.append('(check-sat)(get-model)')
    out=z3('\n'.join(s))
    if out.startswith('unsat'): return None
    m=parse_model(out)
    return [int(m[f'c{v}']) for v in range(n)]
def cycles_in(n,edges,verts,cap=200000):
    vs=set(verts); adj={v:[] for v in vs}
    for (a,b) in edges:
        if a in vs and b in vs: adj[a].append(b); adj[b].append(a)
    cyc=[]
    for s in sorted(vs):
        stack=[(s,[s])]
        while stack:
            x,path=stack.pop()
            for y in adj[x]:
                if y==s and len(path)>=3 and path[1]<path[-1]:
                    cyc.append(path[:])
                    if len(cyc)>cap: return cyc
                elif y>s and y not in path:
                    stack.append((y,path+[y]))
    return cyc
def search(n,edges,k=2,maxit=2000,verbose=False):
    E=list(edges); eid={}
    for t,(a,b) in enumerate(E): eid[(a,b)]=(t,True); eid[(b,a)]=(t,False)
    cons=[]; auxc=0
    for it in range(maxit):
        s=['(set-option :produce-models true)']
        for t in range(len(E)): s.append(f'(declare-const e{t} Bool)')
        s+=cons
        s.append('(check-sat)(get-model)')
        out=z3('\n'.join(s))
        if out.startswith('unsat'): return ('no orientation', it)
        m=parse_model(out)
        arcs=[]
        for t,(a,b) in enumerate(E):
            arcs.append((a,b) if m.get(f'e{t}','true')=='true' else (b,a))
        col=two_dicolour(n,arcs,k)
        if col is None: return ('FOUND', arcs, it)
        # constraint: some monochromatic directed cycle under col
        ors=[]
        for c in range(k):
            cls=[v for v in range(n) if col[v]==c]
            for cy in cycles_in(n,E,cls):
                for d in (cy, cy[::-1]):
                    lits=[]
                    for x,y in zip(d, d[1:]+d[:1]):
                        t,fw=eid[(x,y)]; lits.append(f'e{t}' if fw else f'(not e{t})')
                    ors.append('(and '+' '.join(lits)+')')
        if not ors: return ('colouring has acyclic underlying classes', it)
        cons.append('(assert (or '+' '.join(ors)+'))')
        if verbose and it%20==0: print(' it',it,flush=True)
    return ('maxit',)
def paley7():
    Q={1,2,4}; return 7,[(a,b) for a in range(7) for b in range(a+1,7)]
def mycielski_r(n0,edges0,r):
    # levels 0..r-1, apex
    idx=lambda u,i:i*n0+u
    E=set()
    for (a,b) in edges0:
        E.add((idx(a,0),idx(b,0)))
        for i in range(r-1):
            E.add((idx(a,i),idx(b,i+1))); E.add((idx(b,i),idx(a,i+1)))
    z=r*n0
    for u in range(n0): E.add((idx(u,r-1),z))
    return z+1, sorted(tuple(sorted(e)) for e in E)
if __name__=='__main__':
    n,E=paley7(); print('K7 (3-dicolour needs...)',search(n,E)[0])
    C5=[(i,(i+1)%5) for i in range(5)]
    n,E=mycielski_r(5,C5,2); print('Grotzsch',n,len(E),search(n,E)[0:1])
