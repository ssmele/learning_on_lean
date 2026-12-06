import numpy as np, sys
a=np.fromfile('../t36.bin',dtype=np.uint64).astype(np.int64)
af=a.astype(float)
def fz(rho,th,arr):
    w=np.exp(np.log(rho)*arr)
    return np.sum(w*np.exp(2j*np.pi*th*arr))
for lgX in range(16,33):
    X=2.0**lgX; rho=1-1/X; cut=a[a<=int(18*X)]; cf=cut.astype(float)
    M=2**24; B=max(1,int(np.ceil(18*X/M)))
    w=np.exp(np.log(rho)*cf)
    h=np.bincount(cut//B,weights=w,minlength=M)
    F=np.fft.fft(h)  # index k -> theta = k/(M*B)
    k=np.arange(M//2); th=k/(M*B)
    Q=1/np.maximum(th,1e-300)
    ok=(Q>=16*B)&(Q<=X/4)&(Q>=X**0.5)
    if not ok.any(): continue
    absF2=np.abs(F[:M//2])**2
    frho2=np.sum(np.exp(2*np.log(rho)*cf))
    cand=np.where(ok)[0][np.argsort(-absF2[ok]/th[ok])[:40]]
    best=None
    for i in cand:
        for t in th[i]*(1+np.linspace(-0.02,0.02,41)):
            z=rho*np.exp(2j*np.pi*t); f=fz(rho,t,cf); one=abs(1-z)
            L=(abs(f)**2-frho2-2-2/one)/(2*one)
            if best is None or L>best[0]: best=(L,1/t,abs(f)/np.sqrt(X),)
    L,Qb,fn=best
    print('X=2^%d  best Q=%.4g (Q/X=%.3g, log_X Q=%.3f)  |f|/sqrtX=%.3f  |P|>=%.4g  => weighted avg E >= %.4g ; /X^.75=%.3f  /X^.25=%.2f'%(lgX,Qb,Qb/X,np.log(Qb)/np.log(X),fn,L,L/X,L/X/X**.75,L/X/X**.25))
    sys.stdout.flush()
