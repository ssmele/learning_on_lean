# valid squeeze: F(u)>=Rh*c - k*sqrt(1-u) only where the alternative F(u)<=k*sqrt(1-u) is excluded by F>=Rl*F0
import numpy as np
c=np.sqrt(8/np.pi); import sys; N=int(sys.argv[1]) if len(sys.argv)>1 else 40001; u=np.linspace(0,1,N)**2
def H1(F):
    F=np.concatenate([[0.0],F]); uu=np.concatenate([[0.0],u])   # count any atom at 0
    Fr=np.interp(1-uu,uu,F); return np.sum(0.5*(Fr[1:]+Fr[:-1])*np.diff(F))
k=np.sqrt(2)
def Flow(Rl,Rh):
    base=c*Rl*np.sqrt(u); L=c*Rh-k*np.sqrt(1-u)
    ok=base>k*np.sqrt(1-u)            # alternative branch impossible
    return np.maximum(base,np.where(ok,L,0))
I =lambda Rl,Rh: H1(Flow(Rl,Rh))
II=lambda Rl,Rh: H1(c*np.minimum(Rh*np.sqrt(u),Rl))
print('smooth: I=%.4f II=%.4f'%(I(1,1),II(1,1)))
def feasible(Rh,tol=2e-4):
    for r in np.linspace(0.85,1.0,301):
        if I(r,Rh)<=2+tol and II(r,Rh)>=2-tol: return True
    return False
best=None
for Rh in np.arange(1.0,3.0,0.01):
    if feasible(Rh): best=Rh
print('valid Rbar <=',best, ' limsup A/sqrt x <=', best*c if best else None)
