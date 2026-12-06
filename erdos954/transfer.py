import numpy as np
a=np.fromfile('t36.bin',dtype=np.uint64).astype(np.int64); P=a[1:]
bins=np.arange(-12,-1.99,0.5); rng=np.random.default_rng(2)
def pairs_in(lo,hi):
    r=np.zeros(hi-lo,np.int32)
    for j in range(len(P)):
        aj=P[j]
        if 2*aj<lo: continue
        if aj>=hi: break
        i0=np.searchsorted(P,lo-aj); i1=min(j+1,np.searchsorted(P,hi-aj))
        if i0<i1: r[P[i0:i1]+aj-lo]+=1      # sums distinct within one j
    return r
for k in [23,24,25,26]:
    lo,hi=2**k,2**(k+1); r=pairs_in(lo,hi).astype(np.float64); t=a[(a>=lo)&(a<hi)]
    L=hi-lo; n=np.arange(L); x=(r-r.mean())
    # compute r spectrum by FFT (exact on grid), terms by direct sums at the same Q
    Fr=np.fft.rfft(x); f=np.arange(len(Fr))/L
    PT=[];PR=[]
    for bl in bins:
        Qs=2.0**(k+bl+rng.random(40)*0.5); idx=np.round(L/Qs).astype(int); idx=idx[(idx>0)&(idx<len(Fr))]
        Qg=L/idx
        pt=np.abs(np.exp(2j*np.pi*t[None,:]/Qg[:,None]).sum(1))**2/len(t)
        pr=np.abs(Fr[idx])**2/r.sum()
        PT.append(np.median(pt)); PR.append(np.median(pr))
    print('octave 2^%d: terms n=%d, pair sums %d'%(k,len(t),int(r.sum())))
    print('  log2(Q/X): '+' '.join('%6.1f'%b for b in bins))
    print('  terms P  : '+' '.join('%6.1f'%v for v in PT))
    print('  pairs P  : '+' '.join('%6.1f'%v for v in PR))
    print('  ratio T/R: '+' '.join('%6.2f'%(u/v) for u,v in zip(PT,PR)))
