import numpy as np
a=np.fromfile('t36.bin',dtype=np.uint64).astype(np.int64)
G=np.loadtxt('g36.txt',dtype=np.int64); st=G[:,0].astype(float); gl=G[:,1].astype(float)
big=gl>st/2**10; cs=np.sort((st+gl)[big]); gs=np.sort(st[big])
nxt=np.searchsorted(gs,cs,side='left'); endpos=np.where(nxt<len(gs),gs[np.minimum(nxt,len(gs)-1)],cs)
n=(np.searchsorted(a,endpos,side='right')-np.searchsorted(a,cs,side='left')).astype(float)
rng=np.random.default_rng(3)
print(' k   Nc  steps   births | frac preceded-by-birth (real, null, excess) | excess*steps  excess*Nc | top10%% steps: excess  excess*Nc')
for k in range(24,36):
    X=2.0**k; m=(cs>=X/8)&(cs<2*X); c=cs[m]; w=n[m]
    S=(c[:,None]+c[None,:]); Wt=w[:,None]*w[None,:]; iu=np.triu_indices(len(c)); S=S[iu]; Wt=Wt[iu]
    sel=(S>=X)&(S<2*X); S=S[sel]; Wt=Wt[sel]
    B=gs[(gs>=X)&(gs<2*X)]; Nc=len(B); W=X/2**12
    def frac(Bpos,Ssub):
        j=np.searchsorted(Bpos,Ssub,side='right')-1; ok=j>=0
        return np.mean(ok&((Ssub-Bpos[np.maximum(j,0)])<=W))
    Bn=np.sort(rng.uniform(X,2*X,len(B)))
    fr=frac(B,S); fn=frac(Bn,S); ex=fr-fn
    top=Wt>=np.percentile(Wt,90); fr2=frac(B,S[top]); fn2=frac(Bn,S[top]); ex2=fr2-fn2
    print('%2d %4d %7d %4d   | %.3f %.3f %+.3f | %8.1f   %.2f | %+.3f  %.2f'%(k,Nc,len(S),Nc,fr,fn,ex,ex*len(S),ex*Nc,ex2,ex2*Nc),flush=True)
