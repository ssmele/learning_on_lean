import sys; sys.path.insert(0,'.')
exec(open("fineS.py").read().split("q=3.0; NB=16384")[0])
# fine states at N=256
T=MapQ(3.0,32768); base=T(T.U0); K=2048; kk=np.arange(K+1); cb0=mellinK(T,base,K)
U=nchunk(T,256,0.3); m=T(U); ca=mellinK(T,U,K); cb=mellinK(T,m,K)-cb0
print('N=256:',' '.join('s=%.1f:%.2f'%(s,np.sqrt((((kk>=1)*(1+kk**2.)**-s)*abs(cb)**2).sum()/(((kk>=1)*(1+kk**2.)**-s)*abs(ca)**2).sum())) for s in [1,1.5,2]),flush=True)
# random ensemble
exec(open('lyap2.py').read().split("for q in [2.0")[0].split("import warnings")[0])
rng=np.random.default_rng(99)
def seeds2(T,N=40):
    U0=T.U0; out=[]
    for trial in range(N):
        k=rng.integers(1,40); pos=np.sort(rng.choice(T.NB,k,replace=False)); wts=rng.dirichlet(np.ones(k))*U0.sum()*rng.uniform(0.8,1.2)
        U=np.zeros(T.NB)
        for p,mm in zip(pos,wts):
            W=max(1,int(rng.uniform(0.001,0.3)*T.NB)); W=min(W,T.NB-p); u=np.arange(W+1)/W; U[p:p+W]+=np.diff(mm*np.sqrt(u))
        out.append(U)
    return out
for q in [2.0,2.5,3.0,4.0,6.0]:
    T=MapQ(q,8192); K=512; kk=np.arange(K+1); cb0=mellinK(T,T(T.U0),K); res={1:[],1.5:[],2:[]}
    for U in seeds2(T):
        for it in range(8):
            m=T(U); ca=mellinK(T,U,K)-0; cb=mellinK(T,m,K)-cb0
            for s in res:
                w=(kk>=1)*(1+kk**2.)**-s; a=(w*abs(ca)**2).sum()
                if a>1e-10: res[s].append(np.sqrt((w*abs(cb)**2).sum()/a))
            U=0.7*U+0.3*m
    print('q=%.1f  '%q+'  '.join('s=%.1f: med %.2f max %.2f incr %d/%d'%(s,np.median(v),np.max(v),(np.array(v)>1).sum(),len(v)) for s,v in res.items()),flush=True)
