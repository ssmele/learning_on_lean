import numpy as np
a=np.fromfile('../t36.bin',dtype=np.uint64).astype(float)
for lgX in [31,32,33]:
  X=2.0**lgX; rho=1-1/X; w=np.exp(np.log(rho)*a); fr2=np.sum(w*w)
  tail=np.exp(-2**36/X)
  for Q0 in [1.974e6,1.715e7,2.075e5]:
    best=None
    for Q in Q0*(1+np.linspace(-.004,.004,161)):
        f=np.sum(w*np.exp(2j*np.pi*a/Q)); z=rho*np.exp(2j*np.pi/Q); one=abs(1-z)
        L=(abs(f)**2-fr2-2-2/one)/(2*one)
        if best is None or L>best[0]: best=(L,Q,abs(f)/np.sqrt(X),abs(f)/np.sum(w))
    L,Q,fn,frel=best
    print('X=2^%d Q=%.6g |f|/sqrtX=%.3f |f|/f(rho)=%.3f  (1-rho)|P| >= %.4g = %.2f X^{1/4} = %.3f Q   [tail factor %.1e]'%(lgX,Q,fn,frel,L/X,L/X/X**.25,L/X/Q,tail))
