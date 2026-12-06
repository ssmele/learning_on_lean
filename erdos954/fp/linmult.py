import sys; sys.path.insert(0,'.')
from tmapq import *
def mell(T,D,xi):
    x=0.5*(T.e[1:]+T.e[:-1]); return (D*x**(-0.5)*np.exp(-1j*xi*np.log(x))).sum()
for q in [2.0,2.5,3.0,4.0,6.0]:
    T=MapQ(q,4096); U0=T.U0; base=T(U0); x=0.5*(T.e[1:]+T.e[:-1]); eps=1e-4
    out=[]
    for k in [0,1,2,3,4,6,8,12,16,24,32,48,64]:
        xi=2*np.pi*k/np.log(q)
        lam=[]
        for ph in [0,np.pi/2]:
            D=eps*U0*np.cos(xi*np.log(x)+ph); m=T(U0+D)-base
            filled=(T(U0+D)>0).mean()
            lam.append(mell(T,m,xi)/mell(T,D,xi) if k>0 else (m.sum()/D.sum()))
        out.append((k,lam[0],lam[1],filled))
    print('q=%.1f'%q)
    print('   '+'  '.join('k=%d:%s%.2f'%(k,'' ,abs(l0)) + ('(%+.2f%+.2fi)'%(l0.real,l0.imag) if k<=2 else '') for k,l0,l1,f in out))
