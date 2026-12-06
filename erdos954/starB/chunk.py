import numpy as np
a=np.fromfile('../t36.bin',dtype=np.uint64).astype(np.int64); P=a[1:]
def old_pairs(t0,L):
    old=P[P<t0]; r=np.zeros(L,np.int32)
    for aj in old:
        i0=np.searchsorted(old,t0-aj); i1=min(np.searchsorted(old,t0+L-aj),np.searchsorted(old,aj,side='right'))
        if i0<i1: np.add.at(r,old[i0:i1]+aj-t0,1)
    return r
for k in [26,30]:
    lo,hi=2**k,2**(k+1); idx=np.where((P[1:]>=lo)&(P[1:]<hi))[0]+1
    g=P[idx]-P[idx-1]; order=idx[np.argsort(-g)][:12]   # 12 largest gaps -> cluster starts
    print('scale 2^%d'%k)
    for j in sorted(order):
        t0=P[j]; L=2**(k//2+4)
        r=old_pairs(t0,L); terms=P[(P>=t0)&(P<t0+L)]-t0
        for w in [L//64,L//16,L//4]:
            d=1-r[:w].mean(); n=(terms<w).sum()
            pred=d*np.sqrt(2*w/np.pi)
            print('  t0=%d gap=%d  w=%7d  d=%.3f  n=%4d  pred=%7.1f  ratio=%.2f'%(t0,P[j]-P[j-1],w,d,n,pred,n/pred if pred>0 else np.nan))
