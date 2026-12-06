import numpy as np,sys
g=np.loadtxt(sys.argv[1],dtype=np.int64)
a,gap,em,ep=g.T
for lo in range(10,40):
    m=(a>=2**(lo-1))&(a<2**lo)
    if m.sum()==0: continue
    i=np.argmax(gap*m); j=np.argmax(em*m)
    print(lo, m.sum(), 'maxgap',gap[i],'at',a[i],'g/a^.75=%.3f'%(gap[i]/a[i]**.75),'g/sqrt=%.1f'%(gap[i]/a[i]**.5),' maxE',em[j],'E/a^.75=%.4f'%(em[j]/a[j]**.75),'E/a^.5=%.2f'%(em[j]/a[j]**.5), 'gapE',gap[j],'atE',a[j])
