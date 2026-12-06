import numpy as np,sys
g=np.loadtxt(sys.argv[1],dtype=np.int64)
a,gap,em,ep=g.T
prevE=prevG=None
print('cut  maxE(<=2^k)  E/x^.75  E/x  maxgap  gap/x  expE expG')
for k in range(16,40):
    m=a<2**k
    if not m.any() or a[-1]<2**(k-1): break
    E=em[m].max(); G=gap[m].max(); x=2**k
    eE='' if prevE is None else '%.2f'%np.log2(E/prevE); eG='' if prevG is None else '%.2f'%np.log2(G/prevG)
    print(k,E,'%.4f'%(E/x**.75),'%.2e'%(E/x),G,'%.4f'%(G/x),eE,eG); prevE,prevG=E,G
