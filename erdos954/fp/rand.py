import sys; sys.path.insert(0,'.')
from tmapq import *
rng=np.random.default_rng(int(sys.argv[2])); q=float(sys.argv[1]); NB=1024
T=MapQ(q,NB); U0=T.U0; out=[]
for trial in range(12):
    k=rng.integers(1,12); pos=np.sort(rng.choice(NB,k,replace=False)); wts=rng.dirichlet(np.ones(k))*U0.sum()*rng.uniform(0.7,1.3)
    U=np.zeros(NB)
    for p,mm in zip(pos,wts):
        W=max(1,int(rng.uniform(0.001,0.2)*NB)); W=min(W,NB-p); u=np.arange(W+1)/W; U[p:p+W]+=np.diff(mm*np.sqrt(u))
    beta=rng.uniform(0.15,0.5); mins=9
    for it in range(600):
        m=T(U); dist=np.linalg.norm(U-U0)/np.linalg.norm(U0); sp=np.linalg.norm(m-U)/np.linalg.norm(U0)
        if dist>0.05: mins=min(mins,sp/dist)
        U=(1-beta)*U+beta*m
        if dist<0.02: break
    out.append((k,beta,it,dist,mins))
    print('q=%.2f chunks=%2d beta=%.2f -> iters %3d final dist %.3f  min speed/dist (non-smooth) %.2f'%(q,k,beta,it,dist,mins),flush=True)
