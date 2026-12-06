# renormalized map with general dilation q: cell on [1,q), NB bins of width (q-1)/NB; target [1,q) given self-similar past
import numpy as np
c=np.sqrt(8/np.pi); F0=lambda x:c*np.sqrt(np.maximum(x,0))
class MapQ:
    def __init__(s,q=2.0,NB=2048,J0=64):
        s.q=q; s.NB=NB; s.J0=J0; s.d=(q-1)/NB
        s.e=1+np.arange(NB+1)*s.d; s.U0=F0(s.e[1:])-F0(s.e[:-1])
    def cumcell(s,U,y):            # cumulative mass of the full self-similar measure on [0,y]
        cm=np.concatenate([[0],np.cumsum(U)]); M=cm[-1]; q=s.q
        out=np.zeros_like(y)
        for j in range(0,80):     # levels q^{-j}[1,q), mass scale q^{-j/2}
            out+=q**(-j/2)*np.interp(y*q**j,s.e,cm,left=0,right=M)
            if q**(-j)*1<1e-12: break
        return out
    def __call__(s,U):
        NB=s.NB; J0=s.J0; d=s.d; q=s.q
        # past grid: bins of width d covering [0,1) -> indices; partner histogram with the self-similar measure below 1
        nb_p=int(np.ceil(1/d)); ep=np.arange(nb_p+1)*d; ep[-1]=min(ep[-1],1.0)
        Cp=s.cumcell(np.maximum(U,0),ep/q)*0  # placeholder
        # measure below 1 = levels j>=1: cumulative = sum_{j>=1} q^{-j/2} cm(q^j y)
        cm=np.concatenate([[0],np.cumsum(np.maximum(U,0))]); M=cm[-1]
        C=np.zeros_like(ep)
        for j in range(1,200):
            C+=q**(-j/2)*np.interp(ep*q**j,s.e,cm,left=0,right=M)
            if q**(-j/2)*M<1e-14: break
        H=np.diff(C); H[:J0]=0
        # pairs among past with sum in [1,q): sums index relative to 1
        full=np.fft.irfft(np.fft.rfft(H,4*nb_p+4*NB)**2,4*nb_p+4*NB)
        off=int(round(1/d))
        rfar=0.5*full[off:off+NB]/d
        jj=np.arange(J0); k=(F0((jj+0.5)*d)-F0(np.maximum(jj-0.5,0)*d))/d
        ext=np.concatenate([H[-J0:] if nb_p>=J0 else np.zeros(J0),np.zeros(NB)])
        m=np.zeros(NB); E=0.0
        Hn=np.concatenate([H,np.zeros(NB+off)]); offi=len(H)
        for n in range(NB):
            rn=rfar[n]+np.dot(ext[n+J0-1:n:-1][:J0-1],k[1:J0])
            if E<=0 and rn<1:
                mn=(1-rn)/k[0]; ext[n+J0]=mn; m[n]=mn; Hn[offi+n]=mn
                # pairs of this new mass with earlier new mass in the cell: partner idx offi+n', target n+offi+n'
                jx=np.arange(J0,NB-n)
                if len(jx): rfar[n+jx]+=mn*Hn[jx]/d
                E=0.0
            else:
                E=max(0.0,E+(rn-1)*d)
        return m
