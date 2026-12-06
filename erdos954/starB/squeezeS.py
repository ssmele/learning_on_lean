import numpy as np, sys
c=np.sqrt(8/np.pi); N=20001; u=np.linspace(0,1,N)**2; k=np.sqrt(2)
def H1(F):
    F=np.concatenate([[0.0],F]); uu=np.concatenate([[0.0],u])
    Fr=np.interp(1-uu,uu,F); return np.sum(0.5*(Fr[1:]+Fr[:-1])*np.diff(F))
SUB=int(sys.argv[1]) if len(sys.argv)>1 else 1
def Flow(Rl,Rh):
    base=c*Rl*np.sqrt(u)
    hold=np.where(base>k*np.sqrt(1-u),c*Rh-k*np.sqrt(1-u),0)
    sub=c*Rh*(1-np.sqrt(1-u)) if SUB else 0*u          # F(1)-F(1-u) <= ... subadditivity
    return np.maximum.reduce([base,hold,sub])
def Fup(Rl,Rh):
    # F(u)<=min(Rh F0(u), F(1)=Rl c); subadditivity: F(1)<=F(u)+F(1-u) gives lower bounds only
    return c*np.minimum(Rh*np.sqrt(u),Rl)
I =lambda Rl,Rh: H1(Flow(Rl,Rh))
II=lambda Rl,Rh: H1(Fup(Rl,Rh))
r0=np.sqrt(np.pi)/2; rs=np.linspace(r0,1.0,300)
def minviol(Rh):
    v=[max(I(r,Rh)-2,2-II(r,Rh)) for r in rs]; j=int(np.argmin(v)); return v[j],rs[j]
a,b=1.0,1.4
for _ in range(20):
    m=(a+b)/2
    if minviol(m)[0]<=0: a=m
    else: b=m
print('SUB=%d Rbar<=%.4f F(1)<=%.4f binding Rl=%.4f'%(SUB,a,a*c,minviol(a)[1]))
