import numpy as np,sys
c=np.sqrt(8/np.pi); F0=lambda x:c*np.sqrt(np.maximum(x,0))
X0=2.0**20; lo,hi=float(sys.argv[1]),float(sys.argv[2]); name=sys.argv[3]
x=np.linspace(0,X0,2**16+1); P=0.5*(x[1:]+x[:-1]); M=F0(x[1:])-F0(x[:-1])
gap=(P>=lo*X0)&(P<hi*X0); moved=M[gap].sum(); M[gap]=0
# put the moved mass as a sqrt-chunk starting at hi*X0 of width 0.01 X0
W=0.01*X0; u=np.linspace(0,W,201); cm=moved*np.sqrt(u/W)
P=np.concatenate([P,lo*X0+0.5*(u[1:]+u[:-1])]); M=np.concatenate([M,np.diff(cm)])
np.savez(name,P=P,M=M)
# seed excess E(t)=S(t)-t on grid, S from binned pairs
d=X0/2**16; H=np.bincount((P/d).astype(int),weights=M,minlength=2**16)[:2**16]
pc=np.fft.irfft(np.fft.rfft(H,2**18)**2,2**18)[:2**16]*0.5
S=np.cumsum(pc); t=(np.arange(2**16)+1)*d; E=S-t
print('seed: min E/X0 %.2e  max E/X0 %.2e'%(E.min()/X0,E.max()/X0))
np.save('seedE_%s.npy'%name[:-4],np.stack([t,np.maximum(E,0)]))
