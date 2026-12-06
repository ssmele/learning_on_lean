import sys; sys.path.insert(0,'.')
exec(open("fine.py").read().split("for q in [3.0]:")[0])
q=3.0; NB=16384; T=MapQ(q,NB); U0=T.U0; R0=Rdev(T,U0)
def ngaps(U):
    z=(U<=1e-12).astype(int); dd=np.diff(np.concatenate([[0],z,[0]])); s=np.where(dd==1)[0]; e=np.where(dd==-1)[0]; L=e-s
    return (L>NB/1024).sum()
U=nchunk(T,128,0.3)
for it in range(80):
    A,mA=osc(T,U,R0); dist=np.linalg.norm(U-U0)/np.linalg.norm(U0)
    if it%5==0: print('it %2d  osc A=%.2e  mean=%+.2e  L2dist=%.3f  gaps(>1/1024)=%d  filled=%.2f'%(it,A,mA,dist,ngaps(U),(U>1e-12).mean()),flush=True)
    U=0.7*U+0.3*T(U)
