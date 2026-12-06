import numpy as np
a=np.fromfile('t36.bin',dtype=np.uint64).astype(np.int64)
Q=1974244; lo,hi=2**33,2**33+2**25; nb=12
P=a[1:]; sums=[]
for j in range(len(P)):
    aj=P[j]
    if 2*aj<lo: continue
    if aj>=hi: break
    i0=np.searchsorted(P,lo-aj); i1=min(j+1,np.searchsorted(P,hi-aj))
    if i0<i1: sums.append(P[i0:i1]+aj)
s=np.concatenate(sums); t=a[(a>=lo)&(a<hi)]
center=np.angle(np.exp(2j*np.pi*(t%Q)/Q).mean())/(2*np.pi)
ph=lambda x: (((x%Q)/Q-center)+0.5)%1
hT=np.histogram(ph(t),nb,(0,1))[0]; hS=np.histogram(ph(s),nb,(0,1))[0]
print('terms in window',len(t),'coherence %.2f'%abs(np.exp(2j*np.pi*(t%Q)/Q).mean()))
print('phase bin (centre=0.5):  '+' '.join('%5.2f'%((k+.5)/nb) for k in range(nb)))
print('term share x12        :  '+' '.join('%5.2f'%v for v in hT/len(t)*nb))
print('pair density per int  :  '+' '.join('%5.2f'%v for v in hS/((hi-lo)/nb)))
