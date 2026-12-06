import numpy as np
a=np.fromfile('t36.bin',dtype=np.uint64).astype(np.int64)
P=a[1:]
def window(lo,L):
    hi=lo+L; r=np.zeros(L,np.int64)
    for j in range(len(P)):
        aj=P[j]
        if 2*aj<lo: continue
        if aj>=hi: break
        i0=np.searchsorted(P,lo-aj); i1=min(j+1,np.searchsorted(P,hi-aj))
        if i0<i1: np.add.at(r,P[i0:i1]+aj-lo,1)
    # B(lo-1): positive pairs i<=j with sum<=lo-1, by two pointers
    Pl=P[P<lo]; B=0
    for j in range(len(Pl)): B+=min(j+1,np.searchsorted(Pl,lo-1-Pl[j],side='right'))
    Acnt=np.searchsorted(a,lo-1,side='right')       # terms <= lo-1 incl 0
    E0=B+(Acnt-1)-(lo-1)
    isA=np.zeros(L,bool); t=a[(a>=lo)&(a<hi)]; isA[t-lo]=True
    E=E0+np.cumsum(r+isA-1)
    return r,isA,E,E0
for lo,Q,K in [(2**26,21271,40),(2**30,207446,20),(2**33,1974244,10)]:
    L=K*Q; r,isA,E,E0=window(lo,L); n=np.arange(L)+lo
    assert E.min()>=0, 'E negative?'
    w=np.exp(2j*np.pi*n/Q)
    T=abs(np.sum(w[isA])); Pm=abs(np.sum((r-1)*w)); M=max(E.max(),E0)
    print('lo=2^%d Q=%d K=%d: |terms coef|=%.0f  |pair modulation|=%.0f  bound P-2M(1+piK)=%.0f  M=%d  holds=%s'%(np.log2(lo),Q,K,T,Pm,Pm-2*M*(1+np.pi*K),M,T>=Pm-2*M*(1+np.pi*K)))
    # exact identity check: sum isA*w = sum dE*w - sum (r-1)*w
    dE=np.diff(np.concatenate([[E0],E])); print('   identity residual %.2e'%abs(np.sum(isA*w)-np.sum(dE*w)+np.sum((r-1)*w)))
