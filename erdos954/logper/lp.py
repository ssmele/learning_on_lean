# log-periodic single-chunk ansatz for the limit complementarity problem
# nu = sum_{k<=0... and >0} q^{k/2} mu(q^{-k} .), mu = density on [1,1+w]
# need H(t)=nu*nu([0,t]) (ordered) = 2t on [1,1+w], >= 2t on (1+w,q)
import numpy as np, sys
from scipy.optimize import least_squares
q=float(sys.argv[1]); w=float(sys.argv[2]); n=int(sys.argv[3]) if len(sys.argv)>3 else 80
L=int(np.ceil(60/np.log(q)))                 # levels below
s=(np.arange(n)+0.5)/n; edges=1+w*(np.arange(n+1)/n)**2   # graded mesh
xm=1+w*s**2; dx=np.diff(edges)
def Fmu(y,rho):          # cumulative of mu at points y (vector)
    cm=np.concatenate([[0],np.cumsum(rho*dx)])
    return np.interp(y,edges,cm,left=0,right=cm[-1])
def Fnu(y,rho):          # cumulative of nu over levels -L..1
    out=np.zeros_like(y); M=(rho*dx).sum()
    for k in range(-L,2):
        out+=q**(k/2)*Fmu(y/q**k,rho)
    out+=M*q**(-L/2)/(np.sqrt(q)-1)*(y>0)   # all deeper levels fully below (approx)
    return out
# quadrature nodes of nu below t: levels k<=0 atoms at q^k*xm with mass q^{k/2}*rho*dx (fine sub-quadrature)
SUB=4
def nodes(rho):
    ss=((np.arange(n*SUB)+0.5)/(n*SUB)); xe=1+w*ss**2
    re=np.repeat(rho,SUB); de=2*w*ss/(n*SUB)
    X=[];Mm=[]
    for k in range(-L,1):
        X.append(q**k*xe); Mm.append(q**(k/2)*re*de)
    return np.concatenate(X),np.concatenate(Mm)
def H(t,rho):
    X,Mm=nodes(rho); out=[]
    for tt in np.atleast_1d(t):
        m=X<tt; out.append((Mm[m]*Fnu(tt-X[m],rho)).sum())
    return np.array(out)
def resid(lr):
    rho=np.exp(lr); return H(xm,rho)/(2*xm)-1
# initial guess: smooth density sqrt(2/(pi x)) scaled up to carry the octave's mass in the chunk
M0=np.sqrt(8/np.pi)*(np.sqrt(q)-1)                       # smooth mass per period at scale 1
rho0=M0/(2*np.sqrt(w))/np.sqrt(np.maximum(xm-1,1e-9))     # fresh-chunk shape
sol=least_squares(resid,np.log(rho0),xtol=1e-12,ftol=1e-12,max_nfev=2000)
rho=np.exp(sol.x); r=resid(sol.x)
tg=np.linspace(1+w,q,60)[1:]; tb=np.linspace(1/q*(1+w),1,40)
gap=H(tg,rho)/(2*tg)-1
print('q=%.2f w=%.3f  |resid|max=%.2e  min gap slack=%.3e at t=%.3f  M/M0=%.3f  H(1)/2=%.4f'%(q,w,abs(r).max(),gap.min(),tg[gap.argmin()],(rho*dx).sum()/M0,H(1.0,rho)[0]/2))
# local Holder constant: max over windows [1,1+v] of mu/sqrt(v)
cm=np.concatenate([[0],np.cumsum(rho*dx)])
print('   local const max mu([1,1+v])/sqrt(v) = %.3f   (Rosen rigorous sqrt2=1.414)'%(cm[1:]/np.sqrt(edges[1:]-1)).max())
np.save('rho_%g_%g.npy'%(q,w),rho)
print('   resid profile:',' '.join('%.1e'%v for v in r[::max(1,n//10)]))
print('   gap slack profile:',' '.join('%.1e'%v for v in gap[::6]))
print('   rho min/max: %.3e %.3e ; rho*sqrt(x-1) profile:'%(rho.min(),rho.max()),' '.join('%.2f'%v for v in (rho*np.sqrt(xm-1))[::max(1,n//10)]))
