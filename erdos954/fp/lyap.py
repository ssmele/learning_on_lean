import sys; sys.path.insert(0,'.')
from tmapq import *
def Hss(T,U,nt=200):
    q=T.q; cm=np.concatenate([[0],np.cumsum(np.maximum(U,0))]); M=cm[-1]
    def C(y):
        y=np.asarray(y,float); out=np.zeros_like(y)
        for j in range(0,200):
            out+=q**(-j/2)*np.interp(y*q**j,T.e,cm,left=0,right=M)
            if q**(-j/2)*M<1e-13: break
        return out
    # nodes of nu below q: levels j>=0 of the cell, masses
    xs=[];ms=[]
    xc=0.5*(T.e[1:]+T.e[:-1])
    for j in range(0,60):
        xs.append(xc/q**j); ms.append(np.maximum(U,0)*q**(-j/2))
    xs=np.concatenate(xs); ms=np.concatenate(ms)
    ts=1+(np.arange(nt)+0.5)/nt*(q-1); H=np.array([(ms[xs<t]*C(t-xs[xs<t])).sum() for t in ts])
    return ts,H
def Phi(T,U):
    ts,H=Hss(T,U); return np.mean(np.abs(H-2*ts)/ts**2)*(T.q-1), np.mean((H-2*ts)/ts**2)*(T.q-1)
rng=np.random.default_rng(3)
for q in [2.0,3.0]:
    T=MapQ(q,1024); U0=T.U0; print('q=%g Phi(smooth)=%.4f'%(q,Phi(T,U0)[0]))
    viol=0; tot=0; ratios=[]
    for trial in range(40):
        k=rng.integers(1,10); pos=np.sort(rng.choice(1024,k,replace=False)); wts=rng.dirichlet(np.ones(k))*U0.sum()
        U=np.zeros(1024)
        for p,mm in zip(pos,wts):
            W=max(1,int(rng.uniform(0.002,0.3)*1024)); W=min(W,1024-p); u=np.arange(W+1)/W; U[p:p+W]+=np.diff(mm*np.sqrt(u))
        for it in range(6):
            m=T(U); a,_=Phi(T,U); b,_=Phi(T,m); tot+=1; ratios.append(b/a)
            if b>a: viol+=1
            U=m
    r=np.array(ratios); print('   Phi(T U)/Phi(U): median %.3f max %.3f ; increases %d/%d'%(np.median(r),r.max(),viol,tot),flush=True)
