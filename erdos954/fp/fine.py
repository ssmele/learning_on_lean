import sys; sys.path.insert(0,'.')
exec(open("quad.py").read().split("for q in [3.0,4.0]:")[0])
def nchunk(T,N,cw):
    U=np.zeros(T.NB); edges=np.linspace(0,T.NB,N+1).astype(int)
    for a,b in zip(edges[:-1],edges[1:]):
        M=T.U0[a:b].sum(); W=max(1,int(cw*(b-a))); u=np.arange(W+1)/W; U[a:a+W]+=np.diff(M*np.sqrt(u))
    return U
for q in [3.0]:
    for NB in [8192]:
        T=MapQ(q,NB); U0=T.U0; H0=pastH(T,U0); R0=Rdev(T,U0); base=T(U0); R1=Rdev(T,base)
        print('q=%g NB=%d'%(q,NB))
        for cw in [0.3,0.7]:
            for N in [2,4,8,16,32,64,128,256]:
                U=nchunk(T,N,cw); A,mA=osc(T,U,R0)
                S=pastH(T,U)-H0; qd=pairdens(T,S,S); cq=np.cumsum(qd)*T.d; t=1+(np.arange(T.NB)+0.5)*T.d; cq=cq/np.sqrt(t)
                Q=np.sqrt(np.mean((cq-cq.mean())**2)); Qm=abs(cq.mean())
                m=T(U); B,mB=osc(T,m,R1); ml=base+(T(U0+1e-3*(U-U0))-base)/1e-3; BL,_=osc(T,ml,R1)
                print('   cw=%.1f N=%3d  A=%.2e  N*A=%.3f  mean=%+.1e | Q/A=%.3f Qm/A=%.3f | B/A=%.3f  lin %.3f  out-gaps %.2f'%(cw,N,A,N*A,mA,Q/A,Qm/A,B/A,BL/A,(m<=1e-12).mean()),flush=True)
