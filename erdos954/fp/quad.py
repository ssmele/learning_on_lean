import sys; sys.path.insert(0,'.')
exec(open('gap1.py').read().split("for q in [2.0,3.0,4.0]")[0])
def pastH(T,U):
    q=T.q; d=T.d; nb_p=int(np.ceil(1/d)); ep=np.arange(nb_p+1)*d; ep[-1]=min(ep[-1],1.0)
    cm=np.concatenate([[0],np.cumsum(np.maximum(U,0))]); M=cm[-1]; C=np.zeros_like(ep)
    for j in range(1,200):
        C+=q**(-j/2)*np.interp(ep*q**j,T.e,cm,left=0,right=M)
        if q**(-j/2)*M<1e-14: break
    H=np.diff(C); H[:T.J0]=0; return H
def pairdens(T,H1,H2):
    n=len(H1); NB=T.NB; d=T.d; L=4*n+4*NB
    full=np.fft.irfft(np.fft.rfft(H1,L)*np.fft.rfft(H2,L),L); off=int(round(1/d))
    return 0.5*full[off:off+NB]/d
for q in [3.0,4.0]:
    T=MapQ(q,4096); U0=T.U0; H0=pastH(T,U0); R0=Rdev(T,U0); R1=Rdev(T,T(U0))
    print('q=%.0f   pair density of old terms in the next period (smooth value: r0)'%q)
    for g in [0.1,0.2,0.3,0.45,0.75]:
        U=gapstate(T,0.05,g); S=pastH(T,U)-H0
        r0=pairdens(T,H0,H0); cross=2*pairdens(T,H0,S); qd=pairdens(T,S,S)
        A,_=osc(T,U,R0); B,_=osc(T,T(U),R1)
        print('   g=%.2f  max r0=%.3f | cross range [%+.3f,%+.3f] | quad range [%+.3f,%+.3f] | max(r0+cross)=%.3f  max total=%.3f | B/A=%.2f'%(g,r0.max(),cross.min(),cross.max(),qd.min(),qd.max(),(r0+cross).max(),(r0+cross+qd).max(),B/A),flush=True)
