# renormalized octave map on the unit cell (period 1 octave)
# U[i]: mass in bin i of [1,2) (units: X=1, mass scaled by sqrt(X)); fixed point <=> log-periodic solution
import numpy as np
c=np.sqrt(8/np.pi); F0=lambda q:c*np.sqrt(np.maximum(q,0))
class Map:
    def __init__(s,R=11,J0=64):
        s.R=R; s.NB=2**R; s.J0=J0
        e=1+np.arange(s.NB+1)/s.NB; s.U0=F0(e[1:])-F0(e[:-1])   # smooth cell
    def past_hist(s,U):
        # histogram, at resolution d=1/NB (X=1 -> target octave [1,2) uses past [0,1)), of mass in [u0,1)
        NB=s.NB; d=1.0/NB; H=np.zeros(NB)
        # level j: cell scaled by 2^-j -> occupies [2^-j,2^{1-j}), masses *2^{-j/2}
        j=1
        while 2.0**(1-j)> s.J0*d:
            lo=2.0**-j; nb_l=NB>>j                           # bins of size d spanning level
            if nb_l<1: break
            agg=U.reshape(nb_l, NB//nb_l).sum(1)*2.0**(-j/2) # rebin cell to nb_l bins
            st=int(round(lo/d)); H[st:st+nb_l]+=agg
            j+=1
        H[:s.J0]=0
        return H
    def __call__(s,U,ret_stats=False):
        NB=s.NB; J0=s.J0; d=1.0/NB
        # target octave [1,2) at resolution 1/NB per unit -> in X=1 units the bin is 1/NB too; past hist in units of d
        H=s.past_hist(U)          # past pair partners in [u0,1)
        # include previous octave [1/2,1) explicitly is part of level j=1. Target octave bins: [1,2) with width 1/NB
        full=np.fft.irfft(np.fft.rfft(H,4*NB)**2,4*NB)
        rfar=0.5*full[NB:2*NB]/d
        jj=np.arange(J0); k=(F0((jj+0.5)*d)-F0(np.maximum(jj-0.5,0)*d))/d
        # carry: last J0 bins of level-1 cell (previous octave) at resolution d
        prev=U.reshape(NB//2,2).sum(1)*2**-0.5
        ext=np.concatenate([prev[-J0:],np.zeros(NB)])
        m=np.zeros(NB); E=0.0
        for n in range(NB):
            rn=rfar[n]+np.dot(ext[n+J0-1:n:-1][:J0-1],k[1:J0])
            if E<=0 and rn<1:
                mn=(1-rn)/k[0]; ext[n+J0]=mn; m[n]=mn
                jx=np.arange(J0,NB-n)
                if len(jx): rfar[n+jx]+=mn*H[jx]/d
                E=0.0
            else:
                E=max(0.0,E+(rn-1)*d)
        # new octave [1,2) bins of width d -> but cell has NB bins on [1,2): bin width 1/NB = d. ok
        return m
