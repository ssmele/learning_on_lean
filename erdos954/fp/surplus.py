import sys; sys.path.insert(0,'.')
exec(open('quad.py').read().split("for q in [3.0,4.0]")[0])
for q in [3.0,4.0]:
    T=MapQ(q,4096); U0=T.U0; H0=pastH(T,U0); R0=Rdev(T,U0); base=T(U0); R1=Rdev(T,base); rows=[]
    rng.bit_generator.state=np.random.default_rng(int(q*7)).bit_generator.state
    states=[gapstate(T,0.05,g) for g in np.linspace(0.05,0.8,16)]+[gapstate(T,a,0.3) for a in [0.2,0.4,0.6]]
    for U in seeds(T,30):
        for it in range(6):
            states.append(U.copy()); U=0.7*U+0.3*T(U)
    for U in states:
        A,mA=osc(T,U,R0)
        if A<1e-4: continue
        H=pastH(T,U); rold=pairdens(T,H,H); Sp=np.maximum(rold-1,0).sum()*T.d
        m=T(U); B,_=osc(T,m,R1); ml=base+(T(U0+1e-3*(U-U0))-base)/1e-3; BL,_=osc(T,ml,R1)
        rows.append((A,abs(mA),Sp,B,BL))
    r=np.array(rows); A,M,Sp,B,BL=r.T
    ex=np.maximum(B-BL,0); act=Sp>1e-6
    print('q=%.0f  states %d, with surplus %d'%(q,len(r),act.sum()))
    print('   no-surplus states: max B/A %.3f (linear regime)'%((B/A)[~act].max() if (~act).any() else 0))
    k=ex[act]/Sp[act]; print('   excess/S+: median %.3f  p90 %.3f  max %.3f'%(np.median(k),np.percentile(k,90),k.max()))
    # scaling of S+ with A
    for lo,hi in [(1e-3,5e-3),(5e-3,1e-2),(1e-2,3e-2),(3e-2,1e-1),(1e-1,1)]:
        s=(A>=lo)&(A<hi)
        if s.any(): print('   A in [%g,%g): n=%d  frac with surplus %.2f  median S+/A %.3f  max B/A %.2f'%(lo,hi,s.sum(),act[s].mean(),np.median(Sp[s]/A[s]),(B/A)[s].max()))
