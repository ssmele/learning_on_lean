import sys; sys.path.insert(0,'.')
from tmap import *
from scipy.optimize import newton_krylov, anderson
import warnings; warnings.filterwarnings('ignore')
T=Map(11); NB=T.NB; U0=T.U0; x=1+(np.arange(NB)+.5)/NB
def chunk_seed(nch,w,rng=None):
    U=np.zeros(NB); edges=np.linspace(0,NB,nch+1).astype(int)
    for a,b in zip(edges[:-1],edges[1:]):
        M=U0[a:b].sum(); W=max(1,int(w*(b-a)))
        u=np.arange(W+1)/W; cm=M*np.sqrt(u); U[a:a+W]+=np.diff(cm)
    return U
def G(U,p=2):
    r=T(np.maximum(U,0))-np.maximum(U,0)
    dist=np.linalg.norm(U-U0)/np.linalg.norm(U0)
    return r*(1/dist**p+1)            # deflation away from smooth
res=[]
for nch in [1,2,3,5,8]:
  for w in [0.1,0.3,0.6]:
    U=chunk_seed(nch,w)
    for meth in ['krylov','anderson']:
        try:
            if meth=='krylov': sol=newton_krylov(G,U,f_tol=1e-6,maxiter=60,verbose=False)
            else: sol=anderson(G,U,f_tol=1e-6,maxiter=200)
            ok=True
        except Exception as e:
            sol=getattr(e,'args',[None])[0] if False else None; ok=False
        if ok:
            S=np.maximum(sol,0); r=np.linalg.norm(T(S)-S)/np.linalg.norm(U0)
            dist=np.linalg.norm(S-U0)/np.linalg.norm(U0)
            print('nch=%d w=%.1f %s: CONVERGED resid=%.2e dist_from_smooth=%.3f filled=%.3f maxdens=%.2f'%(nch,w,meth,r,dist,(S>1e-12).mean(),(S/U0).max()),flush=True)
            np.save('fp_%d_%g_%s.npy'%(nch,w,meth),S)
        else:
            print('nch=%d w=%.1f %s: no convergence'%(nch,w,meth),flush=True)
