import numpy as np
src=open('lockcheck.py').read().split('for lo,Q,K in')[0]; exec(src)
nb=200
for lo,Q,K in [(2**33,1974244,10),(2**30,207446,20),(2**26,21271,40)]:
    L=K*Q; r,isA,E,E0=window(lo,L); n=np.arange(L)
    W=np.cumsum(r-1).astype(float)
    mu=-(W[-1]-W[0])/L; D=W+mu*n                       # remove drift (period-to-period trend)
    phb=(((n+lo)%Q)*nb//Q).astype(int)
    prof=np.bincount(phb,D,nb)/np.bincount(phb,None,nb)  # periodic profile
    res=D-prof[phb]; eta=np.abs(res).max(); rng=prof.max()-prof.min()
    tph=phb[isA]; trough=np.argmin(prof)
    # where could records occur under the lemma: profile within mu*Q+2*eta of its min
    allowed=prof<=prof.min()+abs(mu)*Q+2*eta
    print('lo=2^%d Q=%d: profile range=%.0f  nonperiodic |res|max=%.0f (ratio %.2f)  muQ=%.0f'%(np.log2(lo),Q,rng,eta,eta/rng,mu*Q))
    print('   allowed phase fraction by lemma: %.2f ; terms in allowed set: %d/%d ; term phase spread (bins of 1/%d): %d..%d, trough bin %d'%(allowed.mean(),allowed[tph].sum(),len(tph),nb,tph.min(),tph.max(),trough))
    s=''.join('#' if allowed[i] else '.' for i in range(0,nb,4)); print('   allowed:',s)
    t=np.zeros(nb,bool); t[tph]=True; print('   terms  :',''.join('*' if t[i:i+4].any() else ' ' for i in range(0,nb,4)))
