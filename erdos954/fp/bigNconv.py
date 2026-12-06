import sys,time; sys.path.insert(0,'.')
exec(open('bigN.py').read().split("q=3.0")[0])
q=3.0; N=256
for NB in [16384,32768,65536,131072]:
    T=MapQ(q,NB); base=T(T.U0); U=nchunk(T,N,0.3); m=T(U); K=16*N; kk=np.arange(K+1)
    ca=mellin_fft(T,U-T.U0,K); cb=mellin_fft(T,m-base,K); cf=mellin_fft(T,base-T.U0,K)
    out=['s=%.1f:%.2f'%(s,np.sqrt((((kk>=1)*(1+kk**2.)**-s)*abs(cb)**2).sum()/(((kk>=1)*(1+kk**2.)**-s)*abs(ca)**2).sum())) for s in [1,1.5,2]]
    print('NB=%6d  %s | |c1| in %.2e out %.2e floor %.2e | |c_256| in %.2e out %.2e'%(NB,'  '.join(out),abs(ca[1]),abs(cb[1]),abs(cf[1]),abs(ca[256]),abs(cb[256])),flush=True)
