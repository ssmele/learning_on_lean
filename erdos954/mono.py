import numpy as np
G=np.loadtxt('g36.txt',dtype=np.int64); st=G[:,0].astype(float); gl=G[:,1].astype(float); mE=G[:,2].astype(float)
ks=np.arange(16*4,35*4+1)/4
rows=[]
for k in ks:
    X=2**k; m=(st>=X)&(st<2*X); g=gl[m]; e=mE[m]
    p=g/g.sum()
    rows.append(dict(Nc=(g>X/2**10).sum(), Neff=g.sum()**2/(g**2).sum(), ent=np.exp(-(p*np.log(p)).sum()),
                     maxg=g.max()/X, Ebar=(e*g/2).sum()/X/X, maxE=e.max()/X))
import collections
print('quantity   start -> end    #decreases/#steps (quarter-octave)   #decreases per full octave')
for key,want in [('Nc',+1),('Neff',+1),('ent',+1),('maxg',-1),('Ebar',-1),('maxE',-1)]:
    v=np.array([r[key] for r in rows])
    bad=(np.sign(np.diff(v))==-want).sum()
    vo=v[::4]; bado=(np.sign(np.diff(vo))==-want).sum()
    print('%-6s  %10.4g -> %-10.4g   %3d/%d            %d/%d'%(key,v[0],v[-1],bad,len(v)-1,bado,len(vo)-1))
np.save('mono_rows.npy',rows)
