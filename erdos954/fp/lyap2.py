import sys; sys.path.insert(0,'.')
from tmapq import *
from lyapf import Hfast
import warnings; warnings.filterwarnings('ignore')
def parts(T,U):
    t,H=Hfast(T,U); r=(H-2*t)/t**2
    return r
def mellin(T,U,K=6):
    # Mellin coefficients of the cell relative to smooth: sum U_i x_i^{-1/2-i xi_k}, xi_k=2pi k/ln q
    q=T.q; x=0.5*(T.e[1:]+T.e[:-1]); D=np.maximum(U,0)-T.U0
    ks=np.arange(0,K+1); xi=2*np.pi*ks/np.log(q)
    co=np.array([(D*x**(-0.5)*np.exp(-1j*z*np.log(x))).sum() for z in xi])
    return co
rng=np.random.default_rng(5)
def seeds(T,N=50):
    U0=T.U0; out=[]
    for trial in range(N):
        k=rng.integers(1,10); pos=np.sort(rng.choice(T.NB,k,replace=False)); wts=rng.dirichlet(np.ones(k))*U0.sum()*rng.uniform(0.8,1.2)
        U=np.zeros(T.NB)
        for p,mm in zip(pos,wts):
            W=max(1,int(rng.uniform(0.002,0.3)*T.NB)); W=min(W,T.NB-p); u=np.arange(W+1)/W; U[p:p+W]+=np.diff(mm*np.sqrt(u))
        out.append(U)
    return out
for q in [2.0,3.0,4.0]:
    T=MapQ(q,1024); U0=T.U0; r0=parts(T,U0)
    F={'damped |exc|':[], 'two-step |exc|':[], 'one-sided surplus':[], 'one-sided deficit':[], 'Mellin L2 (k=0..6)':[], 'Mellin k>=1 only':[], 'Mellin weighted 1/(1+k)':[]}
    for U in seeds(T):
        for it in range(10):
            m=T(U); Ud=0.7*U+0.3*m; m2=T(m)
            ra=parts(T,U)-r0; rd=parts(T,Ud)-r0; r1=parts(T,m)-r0; r2=parts(T,m2)-r0
            def rec(name,a,b):
                if a>1e-3: F[name].append(b/a)
            rec('damped |exc|',np.abs(ra).mean(),np.abs(rd).mean())
            rec('two-step |exc|',np.abs(ra).mean(),np.abs(r2).mean())
            rec('one-sided surplus',np.maximum(ra,0).mean(),np.maximum(r1,0).mean())
            rec('one-sided deficit',np.maximum(-ra,0).mean(),np.maximum(-r1,0).mean())
            ca=mellin(T,U); cb=mellin(T,m)
            rec('Mellin L2 (k=0..6)',np.linalg.norm(ca),np.linalg.norm(cb))
            rec('Mellin k>=1 only',np.linalg.norm(ca[1:]),np.linalg.norm(cb[1:]))
            w=1/(1+np.arange(len(ca))); rec('Mellin weighted 1/(1+k)',np.linalg.norm(w*ca),np.linalg.norm(w*cb))
            U=Ud
    print('q=%g'%q)
    for k,v in F.items():
        v=np.array(v); print('   %-26s median %.3f  p95 %.3f  max %.3f  increases %d/%d'%(k,np.median(v),np.percentile(v,95),v.max(),(v>1).sum(),len(v)),flush=True)
