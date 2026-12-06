import numpy as np
c=np.sqrt(8/np.pi); N=20001; u=np.linspace(0,1,N)**2
def H1(F):
    Fr=np.interp(1-u,u,F); return np.sum(0.5*(Fr[1:]+Fr[:-1])*np.diff(F))
I =lambda Rl,Rh,k: H1(np.maximum(c*Rl*np.sqrt(u),c*Rh-k*np.sqrt(1-u)))
II=lambda Rl,Rh:   H1(c*np.minimum(Rh*np.sqrt(u),Rl))
def bis(f,a,b,it=40):
    for _ in range(it):
        m=(a+b)/2
        if f(m)<2: a=m
        else: b=m
    return (a+b)/2
def feas(Rh,k): return bis(lambda r:II(r,Rh),0.3,1.0), bis(lambda r:I(r,Rh,k),0.3,1.0)
for name,k in [('DavidS416 sqrt2',np.sqrt(2)),('fresh chunk sqrt(2/pi)',np.sqrt(2/np.pi)),('0.5',0.5),('0.3',0.3),('0.1',0.1)]:
    a,b=1.0,3.0
    for _ in range(30):
        m=(a+b)/2; lo,hi=feas(m,k)
        if lo<=hi: a=m
        else: b=m
    print('%-24s k=%.3f  Rbar<=%.3f  limsup A/sqrt x<=%.3f'%(name,k,a,a*c),flush=True)
