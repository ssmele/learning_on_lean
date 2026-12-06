import sys; sys.path.insert(0,'.')
from tmapq import *
q=float(sys.argv[1]); NB=2048
T=MapQ(q,NB); U0=T.U0
def seed(w):
    U=np.zeros(NB); W=max(1,int(w*NB)); u=np.arange(W+1)/W; U[:W]=np.diff(U0.sum()*np.sqrt(u)); return U
def stats(U):
    z=(U<=1e-12).astype(int); dd=np.diff(np.concatenate([[0],z,[0]])); s=np.where(dd==1)[0]; e=np.where(dd==-1)[0]; L=e-s
    return (L>NB/256).sum(), (L.max()/NB if len(L) else 0)
for w in [0.002,0.02,0.1,0.3]:
    U=seed(w); hist=[]
    for it in range(400):
        m=T(U); sp=np.linalg.norm(m-U)/np.linalg.norm(U0); dist=np.linalg.norm(U-U0)/np.linalg.norm(U0)
        hist.append((it,sp,dist)+stats(U))
        U=0.7*U+0.3*m
        if dist<0.02: break
    h=np.array(hist); i=np.argmin(np.where(h[:,2]>0.05,h[:,1],9))
    print('q=%.2f w=%.3f: iters=%d final dist=%.3f | Nc path %s | min speed(non-smooth) %.3f at dist %.2f'%(q,w,it,dist,' '.join(str(int(v)) for v in h[::max(1,len(h)//8),3]),h[i,1],h[i,2]),flush=True)
    np.save('orb_q%g_w%g.npy'%(q,w),U)
