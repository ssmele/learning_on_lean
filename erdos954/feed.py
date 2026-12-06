import numpy as np
a=np.fromfile('t36.bin',dtype=np.uint64).astype(np.int64)
Q=1974244; lo,hi=2**33,2**33+2**25   # sample window of target sums
band=a[(a>=2**32)&(a<2**35)]
th=np.angle(np.exp(2j*np.pi*(band%Q)/Q).mean())/(2*np.pi)   # phase centre
def ph(x): return ((x-th*Q)/Q+0.5)%1-0.5   # centred phase in [-.5,.5)
# all pairs with sum in [lo,hi): classify by phase of sum, phase of each element, size of smaller
P=a[1:]; rows=[]
for j in range(len(P)):
    aj=P[j]
    if 2*aj<lo: continue
    if aj>=hi: break
    i0=np.searchsorted(P,lo-aj); i1=min(j+1,np.searchsorted(P,hi-aj))
    if i0<i1: rows.append(np.stack([P[i0:i1],np.full(i1-i0,aj)],1))
pr=np.concatenate(rows); s=pr.sum(1); b,c=pr[:,0],pr[:,1]
mid=np.abs(ph(s))<1/6
print('pairs',len(pr),'window',hi-lo,' fraction of sums in middle third %.3f (uniform: .333)'%mid.mean())
print('pair density in middle third %.3f, outer %.3f (relative to 1 per integer)'%(mid.sum()/((hi-lo)/3),(~mid).sum()/((hi-lo)*2/3)))
def cls(x):
    return np.where(x<Q,'small<Q',np.where(np.abs(ph(x))<1/6,'mid','outer'))
cb,cc=cls(b),cls(c)
from collections import Counter
for name,m in [('MIDDLE-third sums',mid),('outer sums',~mid)]:
    cnt=Counter(zip(cb[m],cc[m])); tot=m.sum()
    print(name,{k:'%.3f'%(v/tot) for k,v in sorted(cnt.items(),key=lambda t:-t[1])})
# size distribution of smaller element among middle-third sums
for cut in [1e4,1e6,1e8,2**30,2**32]:
    print('  mid sums with smaller elt < %.0e: %.3f'%(cut,(b[mid]<cut).mean()))
