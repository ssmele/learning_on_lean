import sys, random, time, importlib.util
from collections import deque
spec=importlib.util.spec_from_file_location('d', sys.argv[1]); d=importlib.util.module_from_spec(spec); spec.loader.exec_module(d)
def reach(n,arcs_in_class,src,dst):
    out={}
    for (a,b) in arcs_in_class: out.setdefault(a,[]).append(b)
    seen={src}; q=deque([src])
    while q:
        u=q.popleft()
        if u==dst: return True
        for w in out.get(u,[]):
            if w not in seen: seen.add(w); q.append(w)
    return False
def local(n,E,k=2,steps=3000,seed=0,budget=1200):
    rnd=random.Random(seed); t0=time.time()
    ori={e:rnd.random()<0.5 for e in E}
    for st in range(steps):
        if time.time()-t0>budget: return None
        arcs=[(a,b) if ori[(a,b)] else (b,a) for (a,b) in E]
        col=d.two_dicolour(n,arcs,k)
        if col is None: return arcs, st
        # candidate flips: arc u->v inside a class with a path v ~> u avoiding that arc => flip closes a cycle?
        # flipping u->v to v->u closes a cycle iff there is a path u ~> v in the class (other arcs)
        cls_arcs=[(a,b) for (a,b) in arcs if col[a]==col[b]]
        cands=[]
        sample=rnd.sample(cls_arcs,min(len(cls_arcs),60))
        for (a,b) in sample:
            rest=[x for x in cls_arcs if x!=(a,b)]
            if reach(n,rest,a,b): cands.append((a,b))
        if not cands:
            # no single flip closes a cycle: random perturbation
            for (a,b) in rnd.sample(E,max(1,len(E)//20)): ori[(a,b)]=not ori[(a,b)]
            continue
        a,b=rnd.choice(cands)
        key=(a,b) if (a,b) in ori else (b,a)
        ori[key]=not ori[key]
    return None
if __name__=='__main__':
    C5=[(i,(i+1)%5) for i in range(5)]
    n,E=5,C5
    for lev in range(4):
        n,E=d.mycielski_r(n,E,2)
        chi=lev+4
        if chi<6: continue
        for seed in range(3):
            r=local(n,E,seed=seed,budget=900)
            print(f'M^{lev+1}(C5) n={n} chi={chi} seed {seed}:', 'FOUND delta>=3 at step %d'%r[1] if r else 'not found', flush=True)
            if r:
                print('ARCS', r[0], flush=True); break
