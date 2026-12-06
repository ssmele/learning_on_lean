import sys; sys.path.insert(0,'.')
from tmapq import *
rng=np.random.default_rng(7)
for q in [2.0,2.5,4.0]:
    NB=1024; T=MapQ(q,NB); U0=T.U0; rs=[]; L1=[]
    for trial in range(200):
        k=rng.integers(1,15); pos=np.sort(rng.choice(NB,k,replace=False)); wts=rng.dirichlet(np.ones(k))*U0.sum()*rng.uniform(0.7,1.3)
        U=np.zeros(NB)
        for p,mm in zip(pos,wts):
            W=max(1,int(rng.uniform(0.001,0.3)*NB)); W=min(W,NB-p); u=np.arange(W+1)/W; U[p:p+W]+=np.diff(mm*np.sqrt(u))
        a=rng.uniform(0,1); U=a*U+(1-a)*U0           # range of distances
        m=T(U)
        # compare cumulative (Kolmogorov-type) distances, more natural for measures
        cu=lambda V: np.cumsum(V)
        rs.append(np.abs(cu(m)-cu(U0)).max()/max(np.abs(cu(U)-cu(U0)).max(),1e-12))
        L1.append(np.linalg.norm(m-U0)/np.linalg.norm(U-U0))
    rs=np.array(rs); L1=np.array(L1)
    print('q=%.1f  sup-CDF contraction: median %.3f  max %.3f | L2 ratio median %.3f max %.3f'%(q,np.median(rs),rs.max(),np.median(L1),L1.max()))
