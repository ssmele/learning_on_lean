import numpy as np
c=np.sqrt(8/np.pi); N=20001; u=np.linspace(0,1,N)**2
def H1(F):
    Fr=np.interp(1-u,u,F); return np.sum(0.5*(Fr[1:]+Fr[:-1])*np.diff(F))
I =lambda Rl,Rh,D: H1(c*np.maximum(Rl*np.sqrt(u),Rh-D*(1-np.sqrt(u))))
II=lambda Rl,Rh:   H1(c*np.minimum(Rh*np.sqrt(u),Rl))
def bis(f,a,b,it=40):           # f increasing; root of f=2 in [a,b]
    for _ in range(it):
        m=(a+b)/2
        if f(m)<2: a=m
        else: b=m
    return (a+b)/2
def feasible(Rh,D):
    hiRl=bis(lambda r:I(r,Rh,D),0.5,1.0)   # I<=2  -> Rl<=hiRl (I increasing in Rl)
    loRl=bis(lambda r:II(r,Rh),0.5,1.0)    # II>=2 -> Rl>=loRl
    return loRl,hiRl
for D in [1.2,1.5,2,3,5,10,30,100]:
    a,b=1.0,3.0
    for _ in range(30):
        m=(a+b)/2; lo,hi=feasible(m,D)
        if lo<=hi: a=m
        else: b=m
    lo,hi=feasible(1.0001,D)
    print('D=%5g  Rh_max=%.3f   (at Rh=1.05: Rl in [%.3f,%.3f])'%(D,a,*feasible(1.05,D)),flush=True)
