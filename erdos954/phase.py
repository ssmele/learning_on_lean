import numpy as np
src=open('transfer.py').read().split('for k in')[0]; exec(src)
for k,Q in [(24,207446),(25,207446),(23,207446),(26,1974244)]:
    lo=2**k; K=int((2**k)//Q); hi=lo+K*Q          # whole number of periods
    r=pairs_in(lo,hi).astype(float); t=a[(a>=lo)&(a<hi)]
    n=np.arange(lo,hi)
    T=np.exp(-2j*np.pi*t/Q).sum(); R=np.sum((r-r.mean())*np.exp(-2j*np.pi*n/Q))
    b=a[(a>0)&(a<hi)]; Kact=np.exp(-2j*np.pi*b/Q).sum()   # all smaller partners, crude
    Ksmall=np.exp(-2j*np.pi*a[(a>0)&(a<8*Q)]/Q).sum()
    print('2^%d Q=%d periods=%d: |T|=%.1f |R|=%.0f |R|/|T|=%.0f  sqrt(Q/pi)=%.0f |Ksmall|=%.0f'%(k,Q,K,abs(T),abs(R),abs(R)/abs(T),np.sqrt(Q/np.pi),abs(Ksmall)))
    print('    arg(R/T)=%.3f turn  arg(Ksmall)=%.3f turn  predicted -0.125'%(np.angle(R/T)/(2*np.pi),np.angle(Ksmall)/(2*np.pi)))
