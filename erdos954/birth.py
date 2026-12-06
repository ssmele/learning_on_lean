import numpy as np
G=np.loadtxt('g36.txt',dtype=np.int64); st=G[:,0].astype(float); gl=G[:,1].astype(float)
big=gl>st/2**10                      # big gaps (relative)
cs=np.sort((st+gl)[big])             # cluster starts = ends of big gaps
gs=st[big]                           # big-gap starts
rng=np.random.default_rng(0)
def back(s):
    c=cs[cs<s]; ci=c[c<=s/2]
    if len(ci)==0: return np.nan,np.nan
    j=np.searchsorted(c,s-ci,side='right')-1; ok=j>=0
    sums=ci[ok]+c[j[ok]]; k=np.argmax(sums); return s-sums[k], ci[ok][k]/c[j[ok]][k]
print(' k   n   median delta/s (real)  (null)   frac delta<s*2^-12 real/null   median parent ratio c_i/c_j')
for k in range(20,36):
    X=2.0**k; sel=(gs>=X)&(gs<2*X); S=gs[sel]
    d=np.array([back(s) for s in S]); dn=np.array([back(s) for s in rng.uniform(X,2*X,len(S))])
    r=d[:,0]/S; rn=dn[:,0]/rng.uniform(X,2*X,len(S))
    thr=2.0**-12
    print('%2d %4d   %.2e            %.2e      %.2f / %.2f                    %.3f'%(k,len(S),np.nanmedian(r),np.nanmedian(dn[:,0]/X),np.nanmean(r<thr),np.nanmean(dn[:,0]/X<thr),np.nanmedian(d[:,1])))
