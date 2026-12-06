import numpy as np
G=np.loadtxt('g36.txt',dtype=np.int64); st=G[:,0].astype(float); gl=G[:,1].astype(float)
big=gl>st/2**10; cs=np.sort((st+gl)[big]); ce=np.sort(st[big]); gs=st[big]
rng=np.random.default_rng(1)
def offsets(s,lo,A,B,W):
    a=A[(A>=s*lo)&(A<s)]; b=B[(B>=s*lo)&(B<s)]
    sums=(a[:,None]+b[None,:]).ravel(); sums=sums[np.abs(sums-s)<W]
    return sums-s
edges=np.linspace(-1,1,11)
for name,A,B in [('start+start',cs,cs),('start+end',cs,ce),('end+end',ce,ce)]:
    for k in [28,32,35]:
        X=2.0**k; S=gs[(gs>=X)&(gs<2*X)]; W=X*2**-9
        H=np.zeros(10); Hn=np.zeros(10)
        for s in S:
            o=offsets(s,1/8,A,B,W)/W; H+=np.histogram(o,edges)[0]
            sn=rng.uniform(X,2*X); o=offsets(sn,1/8,A,B,W)/W; Hn+=np.histogram(o,edges)[0]
        print('%-12s k=%d  sums at offset (sum-s)/W in [-1..1] real/null per bin: %s'%(name,k,' '.join('%.2f'%(h/max(hn,1)) for h,hn in zip(H,Hn))),flush=True)
