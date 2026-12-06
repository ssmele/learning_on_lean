import sys,time; sys.path.insert(0,'.')
from tmapq import *
def nchunk(T,N,cw):
    U=np.zeros(T.NB); edges=np.linspace(0,T.NB,N+1).astype(int)
    for a,b in zip(edges[:-1],edges[1:]):
        M=T.U0[a:b].sum(); W=max(1,int(cw*(b-a))); u=np.arange(W+1)/W; U[a:a+W]+=np.diff(M*np.sqrt(u))
    return U
def mellin_fft(T,D,K,L=1<<18):
    # c_k = sum D_i x_i^{-1/2} e^{-i xi_k ln x_i}; resample cumulative of D x^{-1/2} on uniform tau=ln x/ln q grid
    x=0.5*(T.e[1:]+T.e[:-1]); wv=D*x**-0.5
    cw=np.concatenate([[0],np.cumsum(wv)]); tau_e=np.log(T.e)/np.log(T.q)
    tg=np.linspace(0,1,L+1); cg=np.interp(tg,tau_e,cw); mass=np.diff(cg)
    tc=0.5*(tg[1:]+tg[:-1]); f=np.fft.fft(mass*np.exp(-2j*np.pi*0*tc))
    # c_k = sum mass_j e^{-2 pi i k tau_j}
    ph=np.exp(-2j*np.pi*np.arange(K+1)*(0.5/L))
    return f[:K+1]*ph
q=3.0
for N,NB in [(64,16384),(256,65536),(1024,262144)]:
    t=time.time(); T=MapQ(q,NB); base=T(T.U0); U=nchunk(T,N,0.3); m=T(U)
    K=16*N; kk=np.arange(K+1)
    ca=mellin_fft(T,U-T.U0,K); cb=mellin_fft(T,m-base,K)
    out=[]
    for s in [1,1.5,2,3]:
        w=(kk>=1)*(1+kk**2.)**-s; out.append('s=%.1f:%.2f'%(s,np.sqrt((w*abs(cb)**2).sum()/(w*abs(ca)**2).sum())))
    # where is output energy? dominant k of input vs output (weighted s=1.5)
    w=(kk>=1)*(1+kk**2.)**-1.5
    print('N=%4d NB=%d  %s   | argmax_k in %d out %d  (%.0fs)'%(N,NB,'  '.join(out),np.argmax(w*abs(ca)**2),np.argmax(w*abs(cb)**2),time.time()-t),flush=True)
