import numpy as np,sys
al=float(sys.argv[1]); X0=2.0**20; c=np.sqrt(8/np.pi); F0=lambda x:c*np.sqrt(x)
a=np.fromfile('../t36.bin',dtype=np.uint64).astype(float); a=a[(a>0)&(a<X0)]
x=np.linspace(0,X0,2**16+1)
P=np.concatenate([a,0.5*(x[1:]+x[:-1])]); M=np.concatenate([al*np.ones_like(a),(1-al)*(F0(x[1:])-F0(x[:-1]))])
np.savez('mix%s.npz'%sys.argv[1],P=P,M=M)
