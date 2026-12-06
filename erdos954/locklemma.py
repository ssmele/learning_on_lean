import numpy as np, importlib.util, sys
spec=importlib.util.spec_from_file_location('lc','lockcheck.py')
src=open('lockcheck.py').read().split('for lo,Q,K in')[0]; exec(src)
for lo,Q,K in [(2**33,1974244,10),(2**30,207446,20),(2**26,21271,40)]:
    L=K*Q; r,isA,E,E0=window(lo,L); n=np.arange(L,dtype=float)
    W=np.cumsum(r-1).astype(float)            # drive walk (positive pairs only)
    X=np.stack([np.ones(L),n,np.sin(2*np.pi*(n+lo)/Q),np.cos(2*np.pi*(n+lo)/Q)],1)
    coef,*_=np.linalg.lstsq(X[::97],W[::97],rcond=None)
    fit=X@coef; res=W-fit; B=np.hypot(coef[2],coef[3]); mu=-coef[1]
    # residual sup over each period (local noise relevant for locking)
    eta=np.max([res[i*Q:(i+1)*Q].max()-res[i*Q:(i+1)*Q].min() for i in range(K)])/2
    width=np.sqrt((abs(mu)*Q+2*eta)/B)/np.pi if B>0 else np.nan
    ph=(((np.where(isA)[0]+lo)/Q + np.arctan2(coef[3],coef[2])/(2*np.pi))%1)   # phase of sin argument
    print('lo=2^%d Q=%d: B=%.0f  muQ=%.1f  eta(per-period half-range)=%.0f  B/eta=%.2f  predicted half-width=%.3f'%(np.log2(lo),Q,B,mu*Q,eta,B/eta,width))
    print('   term phases of sin-argument (trough at 0.75): mean %.3f, sd %.3f, n=%d'%(np.angle(np.exp(2j*np.pi*ph).mean())/(2*np.pi)%1, np.sqrt(-2*np.log(abs(np.exp(2j*np.pi*ph).mean())))/(2*np.pi), len(ph)))
