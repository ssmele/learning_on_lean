import numpy as np
a=np.fromfile('t36.bin',dtype=np.uint64).astype(np.int64)
bins=np.arange(-14,-1.99,0.5)      # log2(Q/X) bins
rows={}
rng=np.random.default_rng(1)
for k in range(22,36):
    lo,hi=2**k,2**(k+1); b=a[(a>=lo)&(a<hi)].astype(np.float64); n=len(b)
    # random Q's in each log-bin (avoid tracking specific resonances): 60 per bin
    out=[]
    for bl in bins:
        Q=2.0**(k+bl+rng.random(60)*0.5)
        Q=Q[Q>8]
        if len(Q)==0: out.append(np.nan); continue
        ph=np.exp(2j*np.pi*(b[None,:]/Q[:,None]))
        P=np.abs(ph.mean(1))**2*n          # power, random ~1
        out.append(np.median(P))
    rows[k]=out
print('median power (random=~0.7) vs log2(Q/X):')
print('k    '+' '.join('%5.1f'%x for x in bins))
for k,v in rows.items(): print('%2d   '%k+' '.join('%5.1f'%x for x in v))
