import sys; sys.path.insert(0,'.')
exec(open("fine.py").read().split("for q in [3.0]:")[0])
def mellinK(T,U,K):
    x=0.5*(T.e[1:]+T.e[:-1]); D=np.maximum(U,0)-T.U0; lx=np.log(x); w=D*x**-0.5
    xi=2*np.pi*np.arange(K+1)/np.log(T.q)
    return np.array([(w*np.exp(-1j*z*lx)).sum() for z in xi])
q=3.0; NB=16384; T=MapQ(q,NB); base=T(T.U0); K=1024; kk=np.arange(K+1)
cb0=mellinK(T,base,K)
for N in [4,16,64,128]:
    U=nchunk(T,N,0.3); m=T(U); ca=mellinK(T,U,K); cb=mellinK(T,m,K)-cb0
    out=[]
    for s in [1,1.5,2,3]:
        w=(kk>=1)*(1+kk**2.)**(-s); out.append('s=%.1f:%.2f'%(s,np.sqrt((w*abs(cb)**2).sum()/(w*abs(ca)**2).sum())))
    print('N=%3d  one-step ratio  %s'%(N,'  '.join(out)),flush=True)
