import numpy as np
c=np.sqrt(8/np.pi)
N=200001
u=np.linspace(0,1,N)**2            # finer near 0
def H1(F):
    # H(1)=int_0^1 F(1-u) dF(u); F given on grid u
    Fr=np.interp(1-u,u,F)
    dF=np.diff(F); mid=0.5*(Fr[1:]+Fr[:-1])
    return np.sum(mid*dF)
def I(Rl,Rh,D): return H1(c*np.maximum(Rl*np.sqrt(u),Rh-D*(1-np.sqrt(u))))
def II(Rl,Rh):  return H1(c*np.minimum(Rh*np.sqrt(u),Rl))
print('check smooth:',I(1,1,3),II(1,1))
for D in [1.5,2,3,5,10]:
    print('D=%g'%D)
    for Rh in [1.0,1.05,1.1,1.2,1.4,1.7,2.0]:
        # feasible Rl in [0,1]: need I<=2 and II>=2
        ok=[Rl for Rl in np.linspace(0.3,1,141) if I(Rl,Rh,D)<=2+1e-6 and II(Rl,Rh)>=2-1e-6]
        print('   Rh=%.2f feasible Rl: %s'%(Rh,('[%.3f,%.3f]'%(min(ok),max(ok))) if ok else 'none'))
print('max feasible Rh vs D, and min feasible Rl overall')
from scipy.optimize import brentq
for D in [1.2,1.5,2,3,5,10,30,100]:
    best=1.0; lo=1.0
    for Rh in np.linspace(1,3,201):
        ok=[Rl for Rl in np.linspace(0.85,1,151) if I(Rl,Rh,D)<=2+1e-7 and II(Rl,Rh)>=2-1e-7]
        if ok: best=Rh; lo=min(lo,min(ok))
    print('D=%5g  Rh_max=%.3f  Rl_min=%.3f'%(D,best,lo))
