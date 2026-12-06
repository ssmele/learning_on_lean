import numpy as np, sys
R=int(sys.argv[1]); K0=int(sys.argv[2]); NOCT=int(sys.argv[3]); seed=sys.argv[4] if len(sys.argv)>4 else 'smooth'
c=np.sqrt(8/np.pi); F0=lambda q:c*np.sqrt(np.maximum(q,0))
NB=2**R; J0=64
import os
POS=os.environ.get('POS')=='1'
SS=int(os.environ.get('SS','0'))
tag=sys.argv[5] if len(sys.argv)>5 else 'run'
bands=[tuple(map(float,b.split(':'))) for b in sys.argv[6].split(',')] if len(sys.argv)>6 and sys.argv[6]!='none' else []
# global sparse store of mass (positions, masses) for everything >= core
P=[];M=[]
X0=2.0**K0
if seed=='smooth':
    x=np.linspace(0,X0,2**R+1); P.append(0.5*(x[1:]+x[:-1])); M.append(F0(x[1:])-F0(x[:-1]))
elif seed.endswith('.npz'):
    z=np.load(seed); P.append(z['P']); M.append(z['M'])
else:   # true Rosen terms below X0 (scaled so X0 corresponds to 2^K0 integers)
    a=np.fromfile(seed,dtype=np.uint64).astype(float); a=a[(a>0)&(a<X0)]; P.append(a); M.append(np.ones_like(a))
P=np.concatenate(P); M=np.concatenate(M)
X=X0; carry=None
print('oct   Nc(gap>X/2^10)  maxgap/X   mass/F0   activebins',flush=True)
for o in range(NOCT):
    d=X/NB; u0=J0*d
    # histogram of mass in [u0,X) at resolution d, index j = floor(pos/d)
    sel=P>=u0; H=np.bincount((P[sel]/d).astype(np.int64),weights=M[sel],minlength=NB)[:NB]
    lam=float(sys.argv[7]) if len(sys.argv)>7 else 1.0
    if lam!=1.0:
        jj_=np.arange(J0,NB); Hs=F0((jj_+1)*d)-F0(jj_*d)
        if POS:
            dev=H[J0:]-Hs; Hn=Hs+lam*np.maximum(dev,0)+np.minimum(dev,0)
            # conserve mass per partner octave
            oc=np.floor(np.log2((jj_+0.5)*d/X)).astype(int)
            for o_ in np.unique(oc):
                mm=oc==o_; s0=H[J0:][mm].sum(); s1=Hn[mm].sum()
                if s1>0: Hn[mm]*=s0/s1
            H[J0:]=Hn
        elif os.environ.get('CLIP')=='1':
            Hn=np.maximum(Hs+lam*(H[J0:]-Hs),0)
            oc=np.floor(np.log2((jj_+0.5)*d/X)).astype(int)
            for o_ in np.unique(oc):
                mm=oc==o_; s0=H[J0:][mm].sum(); s1=Hn[mm].sum()
                if s1>0: Hn[mm]*=s0/s1
            H[J0:]=Hn
        else:
            H[J0:]=Hs+lam*(H[J0:]-Hs)
    for (b1,b2) in bands:
        j1=int(X*b1/d); j2=int(X*b2/d); jj_=np.arange(j1,j2)
        H[j1:j2]=F0((jj_+1)*d)-F0(jj_*d)
    full=np.fft.irfft(np.fft.rfft(H,4*NB)**2,4*NB)
    rfar=0.5*full[NB:2*NB]/d                       # pairs both in [u0,X), sum in [X,2X)
    # core kernel: pairs (mass at p, core q), q in bin offset j: core mass in [(j-.5)d,(j+.5)d]
    jj=np.arange(J0); k=(F0((jj+0.5)*d)-F0(np.maximum(jj-0.5,0)*d))/d
    m=np.zeros(NB); E=0.0
    if carry is not None: hist_prev=carry          # last J0 bins of previous octave rebinned
    else: hist_prev=np.zeros(J0)
    ext=np.concatenate([hist_prev,m])              # for kernel lookback
    gaps=[];run=0; Earr=np.zeros(NB); RF=[]
    for n in range(NB):
        rn=rfar[n]+np.dot(ext[n+J0-1:n:-1][:J0-1],k[1:J0])
        if E<=0 and rn<1:
            RF.append(rn)
            mn=(1-rn)/k[0]; ext[n+J0]=mn; m[n]=mn
            j=np.arange(J0,NB-n); 
            if len(j): rfar[n+j]+=mn*H[j]/d     # online pairs with earlier mass at offset >= u0
            E=0.0
            if run>0: gaps.append(run); run=0
        else:
            E=max(0.0,E+(rn-1)*d); run+=1
        Earr[n]=E
    if run>0: gaps.append(run)
    gaps=np.array(gaps+[0])*d
    tt=X+(np.arange(NB)+0.5)*d; g0=np.sqrt(2/(np.pi*tt)); ratio=m/(g0*d)
    act=np.nonzero(m)[0]
    print('%3d   %6d        %.4f     %.4f   %d   filled=%.3f  dens/g0 in[%.3f,%.3f] mean %.3f'%(o,(gaps>X/2**10).sum(),gaps.max()/X,(M.sum()+m.sum())/F0(2*X),len(act),len(act)/NB,ratio[act].min() if len(act) else 0,ratio.max(),ratio.mean()),flush=True)
    P=np.concatenate([P,X+(act+0.5)*d]); M=np.concatenate([M,m[act]])
    if SS>0:   # renormalize: past := self-similar extension of the last SS octaves
        lo=X/2**(SS-1); blk=(P>=lo)&(P<2*X); Pb=P[blk]; Mb=M[blk]
        BETA=float(os.environ.get('BETA','1'))
        # unit cell on a fixed grid of the top block, normalized to X: density in relative coords
        nb=NB*SS; edges=lo+(np.arange(nb+1))*(2*X-lo)/nb
        hcur=np.bincount(np.clip(((Pb-lo)/(2*X-lo)*nb).astype(int),0,nb-1),weights=Mb,minlength=nb)/np.sqrt(X)
        global_U=globals().get('U_')
        U=hcur if global_U is None or BETA>=1 else (1-BETA)*global_U*1+BETA*hcur
        globals()['U_']=U
        Pb=0.5*(edges[1:]+edges[:-1]); Mb=U*np.sqrt(X); nz=Mb>0; Pb=Pb[nz]; Mb=Mb[nz]
        PP=[Pb]; MM=[Mb]; j=1
        while 2*X/2**(SS*j) > u0/4:
            PP.append(Pb/2**(SS*j)); MM.append(Mb/2**(SS*j/2)); j+=1
        P=np.concatenate(PP); M=np.concatenate(MM)
    # carry last J0 bins rebinned to next resolution (2d): pairs mass
    tail=m[NB-2*J0:].reshape(J0,2).sum(1); carry=tail
    RF_=np.array(RF); print('   fills %d  r_old<0: %.3f  mean d=%.3f  max d=%.2f'%(len(RF_),(RF_<0).mean() if len(RF_) else 0,(1-RF_).mean() if len(RF_) else 0,(1-RF_).max() if len(RF_) else 0),flush=True)
    np.save('E_%s_%d.npy'%(tag,o),np.stack([X+(np.arange(NB)+0.5)*d,Earr]))
    X*=2
