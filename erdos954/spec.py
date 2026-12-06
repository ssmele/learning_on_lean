import numpy as np
a=np.fromfile('t36.bin',dtype=np.uint64).astype(np.int64)
def spectrum(lo,hi,nb=1<<22):
    b=a[(a>=lo)&(a<hi)]; h=np.bincount(((b-lo)*nb//(hi-lo)),minlength=nb).astype(float)
    P=np.abs(np.fft.rfft(h-h.mean()))**2/len(b)**2   # |mean e(f a)|^2 approx
    f=np.arange(len(P))/(hi-lo)                       # cycles per unit
    return f,P,len(b)
print('band            n    top periods Q (coherence |mean e(a/Q)|)')
for k in range(22,36):
    lo,hi=2**k,2**(k+1); f,P,n=spectrum(lo,hi)
    m=(f>0)&(1/np.maximum(f,1e-30) < (hi-lo)/4)   # at least 4 periods in band
    idx=np.where(m)[0]; top=idx[np.argsort(-P[idx])[:30]]
    # merge near-duplicate peaks
    out=[];
    for i in top:
        Q=1/f[i]
        if all(abs(Q/q-1)>0.05 for q,_ in out): out.append((Q,np.sqrt(P[i])))
        if len(out)==4: break
    print('2^%d'%k,n,'  '.join('%.0f (%.2f)'%(Q,c) for Q,c in out))
