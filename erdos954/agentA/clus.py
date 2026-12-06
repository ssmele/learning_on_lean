import numpy as np
a=np.fromfile('../t36.bin',dtype=np.uint64).astype(np.int64)
g=np.diff(a)
# cluster split: gap > 3*sqrt(a)
br=g>3*np.sqrt(np.maximum(a[:-1],1))
st=np.concatenate([[0],np.where(br)[0]+1]); en=np.concatenate([np.where(br)[0]+1,[len(a)]])
m=en-st; y=a[st]; w=a[en-1]-a[st]
sel=(y>2**28)
print('clusters above 2^28:',sel.sum())
for lo in [28,30,32,34]:
    s=(y>=2**lo)&(y<2**(lo+2))
    mm=m[s];ww=np.maximum(w[s],1);yy=y[s]
    print(lo,'n',s.sum(),'median m',np.median(mm),'max m',mm.max(),'median w/sqrt(y)',np.median(ww/np.sqrt(yy)),
      'median m/sqrt(w)',np.median(mm/np.sqrt(ww)),'max m/sqrt w (m>20)',(mm/np.sqrt(ww))[mm>20].max(),
      'frac m^2/2>2w (m>20)',np.mean((mm**2/2>2*ww)[mm>20]))
# preceding gap vs cluster size
pg=np.concatenate([[1],g[st[1:]-1]])
s=(y>2**30)&(m>10)
print('corr log m vs log w', np.corrcoef(np.log(m[s]),np.log(w[s]+1))[0,1], 'fit slope', np.polyfit(np.log(w[s]+1),np.log(m[s]),1))
print('m/sqrt(w) quantiles',np.quantile(m[s]/np.sqrt(w[s]+1),[.1,.5,.9,.99]))
print('largest clusters:')
for i in np.argsort(-m)[:8]: print(y[i],m[i],w[i],'m/sqrt w=%.2f'%(m[i]/np.sqrt(w[i])),'prev gap',pg[i],'y^.5',int(np.sqrt(y[i])))
np.savez('clus.npz',y=y,m=m,w=w,pg=pg)
