import numpy as np
a=np.fromfile('../t36.bin',dtype=np.uint64).astype(np.int64)
k=np.arange(len(a))  # A(a_k)=k+1 incl 0 ; positive terms count = k
af=a[1:].astype(float); A=np.arange(1,len(a))  # positive terms <= a_k
for c in [np.sqrt(8/np.pi)]:
    Dhi=A-c*np.sqrt(af)          # at term (right-continuous)
    Dlo=(A-1)-c*np.sqrt(af)      # just before term
    for lg in range(20,37,2):
        s=(af>=2**(lg-2))&(af<2**lg)
        print('block (2^%d,2^%d]: max D=%.1f min D=%.1f  x^{1/8}=%.1f  maxD/x^.25=%.2f  max|D|/x^.25=%.2f'%(lg-2,lg,Dhi[s].max(),Dlo[s].min(),2**(lg/8),Dhi[s].max()/2**(lg/4),max(Dhi[s].max(),-Dlo[s].min())/2**(lg/4)))
# fitted constant
print('A(2^36)=',len(a)-1,' sqrt(8x/pi)=',np.sqrt(8*2**36/np.pi))
# phase histogram
t=a[(a>=2**34)]
for Q0 in [1.974e6,1.715e7,2.075e5]:
    best=max(((abs(np.exp(2j*np.pi*t/Q).mean()),Q) for Q in Q0*(1+np.linspace(-.003,.003,601))))
    c,Q=best; ph=np.angle(np.exp(2j*np.pi*t/Q).mean())
    u=((t/Q - ph/(2*np.pi)) % 1.0)
    h=np.histogram(u,bins=12,range=(0,1))[0]
    print('Q=%.6g |mean e(a/Q)|=%.3f  phase hist (centered at 0, 12 bins):'%(Q,c), (np.roll(h,6)/len(t)*12).round(2))
