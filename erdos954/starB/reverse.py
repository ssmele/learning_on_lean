import numpy as np
c=np.sqrt(8/np.pi); N=40001; u=np.linspace(0,1,N)**2
def H1(F):
    Fr=np.interp(1-u,u,F); return np.sum(0.5*(Fr[1:]+Fr[:-1])*np.diff(F))
def bis(f,a,b,it=40):
    for _ in range(it):
        m=(a+b)/2
        if f(m)<2: a=m
        else: b=m
    return (a+b)/2
d=1-u                                   # distance to 1
holder=np.sqrt(2*d)                     # DavidS416: nu((1-d,1]) <= sqrt(2d)
def capmod(Rh,Rl):                       # excess-capacity bound M(d)
    s=np.geomspace(1e-9,4,400)[:,None]
    v=(2*(Rh**2-1)*(1+s)+2*(s+d[None,:]))/(Rl*c*np.sqrt(s))
    return v.min(0)
def I_w(Rl,Rh,w): return H1(c*np.maximum(Rl*np.sqrt(u),Rh*c/c-w/c))   # F>=F(1)-w
def run(name,wfun):
    a,b=1.0,4.0
    for _ in range(25):
        m=(a+b)/2
        w=wfun(m)
        hiRl=bis(lambda r:H1(np.maximum(r*c*np.sqrt(u),m*c-w)),0.3,1.0)
        loRl=bis(lambda r:H1(c*np.minimum(m*np.sqrt(u),r)),0.3,1.0)
        if loRl<=hiRl: a=m
        else: b=m
    print('%-28s Rh_max=%.4f'%(name,a),flush=True)
run('Holder sqrt(2d) only',lambda Rh:holder)
run('capacity M(d) (Rl=0.886)',lambda Rh:capmod(Rh,0.886))
run('min(Holder,capacity)',lambda Rh:np.minimum(holder,capmod(Rh,0.886)))
# global lower bound on Rl (from II with Rh large is weakest)
for Rh in [1.0,1.1,1.3,1.6]:
    print('Rh=%.1f  Rl >= %.4f'%(Rh,bis(lambda r:H1(c*np.minimum(Rh*np.sqrt(u),r)),0.3,1.0)))
