import sys; sys.path.insert(0,'.')
from tmap import *
exec(open('search.py').read().split('def G')[0].split('import warnings')[1].split('\n',1)[1])
T=Map(11); NB=T.NB; U0=T.U0
def gapcount(U):
    z=(U<=1e-12).astype(int); d=np.diff(np.concatenate([[0],z,[0]])); s=np.where(d==1)[0]; e=np.where(d==-1)[0]
    L=e-s; return (L>NB/2**8).sum(), (L.max()/NB if len(L) else 0)
best=[]
for nch,w in [(1,0.1),(1,0.5),(2,0.2),(3,0.3),(5,0.1),(8,0.3)]:
    U=chunk_seed(nch,w); minsp=9; arg=None
    for it in range(300):
        m=T(U); sp=np.linalg.norm(m-U)/np.linalg.norm(U0); dist=np.linalg.norm(U-U0)/np.linalg.norm(U0)
        if dist>0.05 and sp<minsp: minsp=sp; arg=(it,dist,*gapcount(U)); Ubest=U.copy()
        U=0.7*U+0.3*m
        if dist<0.01: break
    print('seed(%d,%.1f): stopped it=%d final dist=%.3f | min speed among non-smooth %.3e at it=%d dist=%.3f Nc=%d maxgap=%.3f'%(nch,w,it,dist,minsp,*arg),flush=True)
    np.save('slow_%d_%g.npy'%(nch,w),Ubest)
