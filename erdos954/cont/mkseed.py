import numpy as np,sys
N=int(sys.argv[1]); w=float(sys.argv[2]); X0=2.0**20; c=np.sqrt(8/np.pi)
F0=lambda x:c*np.sqrt(x)
P=[];M=[]
# below 2^10 smooth fine bins; then N chunks per octave up to X0
x=np.linspace(0,2**10,4097); P.append(0.5*(x[1:]+x[:-1])); M.append(F0(x[1:])-F0(x[:-1]))
edges=2.0**np.arange(10,20+1e-9,1/N)
for a,b in zip(edges[:-1],edges[1:]):
    m=F0(b)-F0(a); W=w*(b-a)
    u=np.linspace(0,W,201); cm=m*np.sqrt(u/W)          # sqrt-chunk cumulative
    P.append(a+0.5*(u[1:]+u[:-1])); M.append(np.diff(cm))
np.savez('seedN%d.npz'%N,P=np.concatenate(P),M=np.concatenate(M))
