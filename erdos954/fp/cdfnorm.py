import sys; sys.path.insert(0,'.')
exec(open('lyap2.py').read().split("for q in [2.0")[0])
def Rdev(T,U):
    # F(t)/F0(t) over one log-period t in [1,q): F = full self-similar cumulative
    q=T.q; cm=np.concatenate([[0],np.cumsum(np.maximum(U,0))]); M=cm[-1]
    tau=np.linspace(0,1,513)[:-1]; t=q**tau
    F=np.zeros_like(t)
    for j in range(0,400):
        F+=q**(-j/2)*np.interp(t*q**j,T.e,cm,left=0,right=M)
        if q**(-j/2)*M<1e-14: break
    R=F/(np.sqrt(8/np.pi)*np.sqrt(t)); return R
for q in [2.0,2.5,3.0,4.0,6.0]:
    T=MapQ(q,4096); R0=Rdev(T,T.U0); out=[];out2=[]
    rng.bit_generator.state=np.random.default_rng(int(q*100)+1).bit_generator.state
    for U in seeds(T,40):
        for it in range(10):
            m=T(U)
            a=Rdev(T,U)-R0; b=Rdev(T,m)-R0
            A=np.sqrt(np.mean((a-a.mean())**2)); B=np.sqrt(np.mean((b-b.mean())**2))
            if A>1e-4: out.append(B/A)
            A2=np.sqrt(np.mean(a**2)); B2=np.sqrt(np.mean(b**2))
            if A2>1e-4: out2.append(B2/A2)
            U=0.7*U+0.3*m
    o=np.array(out); o2=np.array(out2)
    print('q=%.1f  L2 osc of F/F0: median %.3f p99 %.3f max %.3f incr %d/%d | with mean: median %.3f max %.3f incr %d/%d'%(q,np.median(o),np.percentile(o,99),o.max(),(o>1).sum(),len(o),np.median(o2),o2.max(),(o2>1).sum(),len(o2)),flush=True)
