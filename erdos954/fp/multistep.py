import sys,time; sys.path.insert(0,'.')
exec(open('bigN.py').read().split("q=3.0")[0])
MMAX=int(sys.argv[3]) if len(sys.argv)>3 else 20
q=3.0; N=int(sys.argv[1]); NBs=[int(x) for x in sys.argv[2].split(',')]
for NB in NBs:
    t=time.time(); T=MapQ(q,NB); base=T(T.U0); U=nchunk(T,N,0.3); K=16*N; kk=np.arange(K+1)
    W={s:(kk>=1)*(1+kk**2.)**-s for s in [1,1.5,2]}
    def norms(V):
        c=mellin_fft(T,V-T.U0,K); return {s:np.sqrt((W[s]*abs(c)**2).sum()) for s in W}, abs(c[0])
    n0,m0=norms(U); line=[]
    for it in range(1,MMAX+1):
        U=0.7*U+0.3*T(U)
        if it in (1,2,5,10,20):
            n,m=norms(U); line.append('m=%2d: '%it+' '.join('%.2f'%(n[s]/n0[s]) for s in W))
    print('N=%d NB=%6d  [ratios s=1 1.5 2]  %s  (%.0fs)'%(N,NB,' | '.join(line),time.time()-t),flush=True)
