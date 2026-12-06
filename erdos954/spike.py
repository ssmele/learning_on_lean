import numpy as np,sys
from collections import Counter
a=np.fromfile(sys.argv[1],dtype=np.uint64).astype(np.int64)
lo,hi=int(sys.argv[2]),int(sys.argv[3])
gap=np.diff(a)
cid=np.concatenate([[0],np.cumsum(gap>3*np.sqrt(np.maximum(a[:-1],1)))])
cnt=Counter()
for j in range(1,np.searchsorted(a,hi)):
    aj=a[j]; i0=np.searchsorted(a,lo-aj); i1=min(j+1,np.searchsorted(a,hi-aj))
    if i0>=i1: continue
    for c,n in Counter(cid[i0:i1].tolist()).items(): cnt[(c,cid[j])]+=n
tot=sum(cnt.values()); print('pairs in window',tot,'len',hi-lo,'excess',tot-(hi-lo))
def info(c):
    idx=np.where(cid==c)[0]; return '%d terms @%d w%d'%(len(idx),a[idx[0]],a[idx[-1]]-a[idx[0]])
for (c1,c2),n in cnt.most_common(15):
    print(n, info(c1),'+',info(c2))
