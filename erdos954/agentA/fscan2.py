import numpy as np, sys
a=np.fromfile('../t36.bin',dtype=np.uint64).astype(np.int64)
M=2**24
for lgX in range(14,34):
    X=2.0**lgX; rho=1-1/X; cut=a[a<=int(18*X)]; cf=cut.astype(float)
    B=max(1,int(np.ceil(18*X/M))); Mb=int(np.ceil((cut[-1]+1)/B))
    w=np.exp(np.log(rho)*cf); fr2=np.sum(w*w)
    h=np.bincount(cut//B,weights=w,minlength=Mb)
    n=1<<int(np.ceil(np.log2(Mb*2)))
    F=np.fft.rfft(h,n=n); k=np.arange(len(F)); th=k/(n*B)
    with np.errstate(divide='ignore'): Q=1/th
    ok=(Q>=max(16*B,X**0.3))&(Q<=X/16)
    one=np.abs(1-rho*np.exp(2j*np.pi*th))
    Lap=(np.abs(F)**2-fr2-2-2/np.maximum(one,1e-300))/(2*np.maximum(one,1e-300))
    idx=np.where(ok)[0]
    cand=idx[np.argsort(-Lap[idx])[:15]]
    best=(-1e300,0,0)
    for i in cand:
        for t in th[i]*(1+np.linspace(-0.01,0.01,21)):
            z=rho*np.exp(2j*np.pi*t); f=np.sum(w*np.exp(2j*np.pi*t*cf)); o=abs(1-z)
            L=(abs(f)**2-fr2-2-2/o)/(2*o)
            if L>best[0]: best=(L,1/t,abs(f)/np.sqrt(X))
    L,Qb,fn=best
    print('X=2^%d Qmin=%.3g best Q=%.4g =X^%.3f |f|/sqrtX=%.3f  bound (1-rho)|P|>=%.4g = X^%.3f = %.3f*Q'%(lgX,max(16*B,X**.3),Qb,np.log(Qb)/np.log(X),fn,L/X,np.log(max(L/X,1))/np.log(X),L/X/Qb)); sys.stdout.flush()
