import numpy as np
g=np.loadtxt('../g36.txt',dtype=np.int64); a,gap,em,ep=g.T
x=(a+gap).astype(float)
rows=[]
for k in range(10,36):
    m=(a>=2**k)&(a<2**(k+1))
    d=(gap[m]/x[m]).max(); e=(em[m]/np.maximum(ep[m],1)).max()
    # mean over band of top-5 gaps
    d5=np.sort(gap[m]/x[m])[-5:].mean()
    rows.append((k,d,d5,e))
    print(k,'%.5f %.5f %.2e  1/d=%.1f 1/d5=%.1f e^-1/2=%.1f'%(d,d5,e,1/d,1/d5,e**-0.5))
r=np.array(rows)
for col,name in [(1,'maxgap'),(2,'top5gap'),(3,'maxE/x')]:
    y=r[:,col]; k=r[:,0]; s=k>=16
    p=np.polyfit(k[s],np.log(y[s]),1); 
    lin=np.polyfit(k[s],1/y[s] if col<3 else y[s]**-0.5,1)
    res_pow=np.std(np.log(y[s])-np.polyval(p,k[s]))
    pred=1/np.polyval(lin,k[s]) if col<3 else np.polyval(lin,k[s])**-2
    res_log=np.std(np.log(y[s])-np.log(pred))
    print(name,'power exponent per doubling %.3f resid %.3f | 1/log fit slope %.2f intercept-k0 %.1f resid %.3f'%(p[0],res_pow,lin[0],-lin[1]/lin[0],res_log))
