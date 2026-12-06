import sys; sys.path.insert(0,'.')
exec(open('lyap2.py').read().split("for q in [2.0")[0])
K=128
for q in [2.0,3.0,4.0]:
    T=MapQ(q,4096); kk=np.arange(K+1); res={}
    rng.bit_generator.state=np.random.default_rng(int(q*10)).bit_generator.state
    for U in seeds(T,25):
        for it in range(10):
            m=T(U); ca=np.abs(mellin(T,U,K))**2; cb=np.abs(mellin(T,m,K))**2
            for s in [0.5,1.0,1.5,2.0]:
                w=(1+kk**2)**(-s)
                for name,wa in [('all k',w),('k>=1',w*(kk>=1))]:
                    a=(wa*ca).sum(); b=(wa*cb).sum()
                    if a>1e-7: res.setdefault((s,name),[]).append(np.sqrt(b/a))
            U=0.7*U+0.3*m
    print('q=%g (NB=4096, K=%d)'%(q,K))
    for key,v in sorted(res.items()):
        v=np.array(v); print('   s=%.1f %-6s median %.3f  p99 %.3f  max %.3f  increases %d/%d'%(key[0],key[1],np.median(v),np.percentile(v,99),v.max(),(v>1).sum(),len(v)),flush=True)
