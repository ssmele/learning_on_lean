import numpy as np
a=np.fromfile('t36.bin',dtype=np.uint64).astype(np.int64)
G=np.loadtxt('g36.txt',dtype=np.int64); st=G[:,0].astype(float); gl=G[:,1].astype(float)
big=gl>st/2**10; cs=(st+gl)[big]; o=np.argsort(cs); cs=cs[o]; gs=np.sort(st[big])
# cluster size = number of terms from cluster start to next big-gap start
nxt=np.searchsorted(gs,cs,side='left'); endpos=np.where(nxt<len(gs),gs[np.minimum(nxt,len(gs)-1)],cs)
n=np.searchsorted(a,endpos,side='right')-np.searchsorted(a,cs,side='left')
rng=np.random.default_rng(2)
def wsums(s,lo,W):
    m=(cs>=s*lo)&(cs<s); c=cs[m]; w=n[m].astype(float)
    S=(c[:,None]+c[None,:]); Wt=(w[:,None]*w[None,:])
    iu=np.triu_indices(len(c)); S=S[iu]; Wt=Wt[iu]; sel=np.abs(S-s)<W
    return (S[sel]-s)/W, Wt[sel]
for fw in [9,12]:
  edges=np.linspace(-1,1,11)
  for k in [28,32,35]:
    X=2.0**k; S0=gs[(gs>=X)&(gs<2*X)]; W=X*2.0**-fw; H=np.zeros(10); Hn=np.zeros(10)
    for s in S0:
        off,wt=wsums(s,1/8,W); H+=np.histogram(off,edges,weights=wt)[0]
        sn=rng.uniform(X,2*X); off,wt=wsums(sn,1/8,W); Hn+=np.histogram(off,edges,weights=wt)[0]
    print('W=X/2^%d k=%d weighted real/null: %s'%(fw,k,' '.join('%.2f'%(h/max(hn,1e-9)) for h,hn in zip(H,Hn))),flush=True)
