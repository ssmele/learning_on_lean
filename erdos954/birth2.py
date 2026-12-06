import numpy as np
G=np.loadtxt('g36.txt',dtype=np.int64); st=G[:,0].astype(float); gl=G[:,1].astype(float)
big=gl>st/2**10; cs=np.sort((st+gl)[big]); gs=st[big]
rng=np.random.default_rng(0)
def back(s,lo):
    c=cs[(cs<s)&(cs>=s*lo)]; ci=c[c<=s/2]
    if len(ci)==0: return np.nan,np.nan
    j=np.searchsorted(c,s-ci,side='right')-1; ok=j>=0
    if not ok.any(): return np.nan,np.nan
    sums=ci[ok]+c[j[ok]]; k=np.argmax(sums); return s-sums[k], ci[ok][k]/c[j[ok]][k]
for m in [3,5,7]:
    lo=2.0**-m
    print('parents >= s/2^%d:   k  n  median(delta/s) real  null   ratio   median parent c_i/c_j'%m)
    for k in [24,28,32,35]:
        X=2.0**k; S=gs[(gs>=X)&(gs<2*X)]; Sn=rng.uniform(X,2*X,len(S))
        d=np.array([back(s,lo) for s in S]); dn=np.array([back(s,lo) for s in Sn])
        a=np.nanmedian(d[:,0]/S); b=np.nanmedian(dn[:,0]/Sn)
        print('                      %2d %3d   %.2e      %.2e   %.2f    %.3f'%(k,len(S),a,b,a/b,np.nanmedian(d[:,1])),flush=True)
