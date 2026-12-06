import sys; sys.path.insert(0,'.')
src=open('s15.py').read()
exec(src.split("# fine states at N=256")[0])
exec(src.split("# random ensemble")[1].split("for q in [2.0,2.5")[0])
exec(open('cdfnorm.py').read().split("for q in [2.0,2.5")[0].split("rng=")[0]) if False else None
exec(open("gap1.py").read().split("for q in [2.0,3.0,4.0]")[0])
rng=np.random.default_rng(99)
for q in [2.0,2.5,3.0,4.0,6.0]:
    T=MapQ(q,8192); K=512; kk=np.arange(K+1); cb0=mellinK(T,T(T.U0),K); w=(kk>=1)*(1+kk**2.)**-1.5
    R0=Rdev(T,T.U0); rows=[]
    for U in seeds2(T):
        for it in range(8):
            m=T(U); ca=mellinK(T,U,K); cb=mellinK(T,m,K)-cb0
            a=np.sqrt((w*abs(ca)**2).sum()); b=np.sqrt((w*abs(cb)**2).sum())
            mean=abs(ca[0]); rows.append((b/a,abs(Rdev(T,U)-R0).mean(),(Rdev(T,U)-R0).mean(),a,(U<=1e-12).mean()))
            U=0.7*U+0.3*m
    r=np.array(rows); v=r[:,0]>1
    if v.any():
        for row in r[v]: print('q=%.1f VIOL ratio %.2f  |R-R0| mean-abs %.2e  signed mean %.2e  norm %.2e  gapfrac %.2f'%(q,*row),flush=True)
    rel=np.abs(r[:,2])/r[:,3]
    print('q=%.1f  signed-mean/norm: all median %.2f ; violators %s'%(q,np.median(rel),' '.join('%.2f'%x for x in rel[v])),flush=True)
