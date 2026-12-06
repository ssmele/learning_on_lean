import sys,time; sys.path.insert(0,'.')
from tmapq import *
def Hfast(T,U):
    q=T.q; d=T.d; cm=np.concatenate([[0],np.cumsum(np.maximum(U,0))]); M=cm[-1]
    n=int(np.ceil(q/d)); ep=np.arange(n+1)*d
    C=np.zeros(n+1)
    for j in range(0,400):
        C+=q**(-j/2)*np.interp(ep*q**j,T.e,cm,left=0,right=M)
        if q**(-j/2)*M<1e-14: break
    h=np.diff(C)                                  # bin masses on [0,q)
    conv=np.fft.irfft(np.fft.rfft(h,2*n)**2,2*n)[:n]   # ordered pair mass with bin-index sum
    H=np.cumsum(conv)                             # H at t=(k+1)d approx
    t=(np.arange(n)+1)*d
    sel=(t>=1)&(t<q); return t[sel],H[sel]
def Phi(T,U):
    t,H=Hfast(T,U); r=(H-2*t)/t**2; return np.mean(np.abs(r))*(T.q-1), np.mean(r)*(T.q-1)
rng=np.random.default_rng(3)
for q in [2.0,3.0,4.0]:
    T=MapQ(q,1024); U0=T.U0; t0=time.time(); p0=Phi(T,U0)
    print('q=%g Phi(smooth)=%.4f signed %.4f (%.3fs)'%(q,*p0,time.time()-t0),flush=True)
    viol=0; tot=0; ratios=[]
    for trial in range(60):
        k=rng.integers(1,10); pos=np.sort(rng.choice(1024,k,replace=False)); wts=rng.dirichlet(np.ones(k))*U0.sum()*rng.uniform(0.8,1.2)
        U=np.zeros(1024)
        for p,mm in zip(pos,wts):
            W=max(1,int(rng.uniform(0.002,0.3)*1024)); W=min(W,1024-p); u=np.arange(W+1)/W; U[p:p+W]+=np.diff(mm*np.sqrt(u))
        for it in range(8):
            m=T(U); a=Phi(T,U)[0]-p0[0]; b=Phi(T,m)[0]-p0[0]
            if a>0.01:
                tot+=1; ratios.append(b/a); viol+=b>a
            U=m
    r=np.array(ratios); print('   excess Phi ratio after one step: median %.3f max %.3f ; increases %d/%d'%(np.median(r),r.max(),viol,tot),flush=True)
