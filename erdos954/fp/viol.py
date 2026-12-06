import sys; sys.path.insert(0,'.')
exec(open('cdfnorm.py').read().split("for q in [2.0,2.5")[0])
q=2.0; T=MapQ(q,4096); R0=Rdev(T,T.U0)
rng.bit_generator.state=np.random.default_rng(int(q*100)+1).bit_generator.state
def gaps(U):
    z=(U<=1e-12).astype(int); dd=np.diff(np.concatenate([[0],z,[0]])); s=np.where(dd==1)[0]; e=np.where(dd==-1)[0]; L=e-s
    return (L>T.NB/256).sum(), (L.max()/T.NB if len(L) else 0), (U>1e-12).mean()
for si,U in enumerate(seeds(T,40)):
    for it in range(10):
        m=T(U); a=Rdev(T,U)-R0; b=Rdev(T,m)-R0
        A=np.sqrt(np.mean((a-a.mean())**2)); B=np.sqrt(np.mean((b-b.mean())**2))
        if A>1e-4 and B>A:
            ca=np.abs(mellin(T,U,24)); cb=np.abs(mellin(T,m,24))
            print('seed %d it %d: ratio %.2f  osc %.4f->%.4f  mean %.3f->%.3f  [gaps>1/256, maxgap, filled] %s -> %s'%(si,it,B/A,A,B,a.mean(),b.mean(),'%d %.3f %.2f'%gaps(U),'%d %.3f %.2f'%gaps(m)))
            print('     |c_k| before:',' '.join('%.3f'%v for v in ca[1:9])); print('     |c_k| after :',' '.join('%.3f'%v for v in cb[1:9]))
        U=0.7*U+0.3*m
