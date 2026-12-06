import sys; sys.path.insert(0,'.')
exec(open("quad.py").read().split("for q in [3.0,4.0]:")[0])
for q in [3.0,4.0]:
    T=MapQ(q,4096); U0=T.U0; H0=pastH(T,U0); R0=Rdev(T,U0); base=T(U0); R1=Rdev(T,base); rows=[]
    rng.bit_generator.state=np.random.default_rng(int(q*7)).bit_generator.state
    states=[gapstate(T,0.05,g) for g in np.linspace(0.05,0.8,16)]+[gapstate(T,a,0.3) for a in [0.2,0.4,0.6]]
    for U in seeds(T,30):
        for it in range(6):
            states.append(U.copy()); U=0.7*U+0.3*T(U)
    tau=None
    for U in states:
        A,mA=osc(T,U,R0)
        if A<1e-3: continue
        S=pastH(T,U)-H0; qd=pairdens(T,S,S)
        cq=np.cumsum(qd)*T.d; t=1+(np.arange(T.NB)+0.5)*T.d; cq=cq/np.sqrt(t)    # cumulative quad, normalized like F/F0 deviation
        Q=np.sqrt(np.mean((cq-cq.mean())**2)); Qm=abs(cq.mean())
        m=T(U); B,_=osc(T,m,R1); ml=base+(T(U0+1e-3*(U-U0))-base)/1e-3; BL,_=osc(T,ml,R1)
        rows.append((A,B,BL,Q,Qm))
    r=np.array(rows); A,B,BL,Q,Qm=r.T
    ex=np.maximum(B-BL,0)
    K=ex/np.maximum(Q+Qm,1e-12)
    print('q=%.0f n=%d  excess/(Q_osc+Q_mean): median %.2f p90 %.2f max %.2f | Q/A median %.3f max %.3f | corr(excess,Q+Qm)=%.2f'%(q,len(r),np.median(K),np.percentile(K,90),K.max(),np.median((Q+Qm)/A),((Q+Qm)/A).max(),np.corrcoef(ex,Q+Qm)[0,1]))
    # does Q scale like A^2?
    lA=np.log(A); lQ=np.log(Q+Qm); sl=np.polyfit(lA,lQ,1)[0]; print('   fit log(Q) vs log(A): slope %.2f'%sl)
