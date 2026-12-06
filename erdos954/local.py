import numpy as np,sys
a=np.fromfile(sys.argv[1],dtype=np.uint64).astype(np.int64)
g0=int(sys.argv[2]); 
k=np.searchsorted(a,g0); G0=a[k]; G1=a[k+1]  # gap (G0,G1)
lo,hi=G0-(G1-G0)//2, G1
# reps per n in [lo,hi), grouped by size class of smaller element
L=hi-lo; r=np.zeros(L,np.int64); cls=np.zeros((L//1000+1, 6),np.int64)
bounds=[0,1e3,1e5,1e7,1e9,1e19]
for j in range(1,np.searchsorted(a,hi)):
    aj=a[j]; i0=np.searchsorted(a,lo-aj); i1=min(j+1,np.searchsorted(a,hi-aj))
    if i0>=i1: continue
    s=a[i0:i1]+aj-lo; np.add.at(r,s,1)
    c=np.digitize(a[i0:i1],bounds)-1; np.add.at(cls,(s//1000,c),1)
E=np.cumsum(r-1)
# align: E at lo-1 unknown; report relative
print('gap',G0,G1,'len',G1-G0)
print('max rel E in window',E.max()-E[0],'at',lo+E.argmax())
tot=cls.sum(0); print('pairs by smaller-element class [0,1e3),[1e3,1e5),[1e5,1e7),[1e7,1e9),[1e9,..):',tot[:5],' window',L)
# per 1/10 window: excess
blk=L//10
for b in range(10):
    seg=r[b*blk:(b+1)*blk]; print(b, 'reps',seg.sum(),'len',blk,'excess',seg.sum()-blk, 'gapstart' if lo+b*blk<=G0<lo+(b+1)*blk else '')
