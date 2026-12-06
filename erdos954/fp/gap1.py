import sys; sys.path.insert(0,'.')
exec(open('cdfnorm.py').read().split("for q in [2.0,2.5")[0])
def osc(T,U,R0):
    a=Rdev(T,U)-R0; return np.sqrt(np.mean((a-a.mean())**2)), a.mean()
def gapstate(T,a,g,cw=0.3):
    U=T.U0.copy(); NB=T.NB; i0=int(a*NB); i1=min(NB,int((a+g)*NB))
    M=U[i0:i1].sum(); U[i0:i1]=0
    W=max(1,int(cw*(i1-i0))); i2=min(NB,i1+W); u=np.arange(i2-i1+1)/(i2-i1); U[i1:i2]+=np.diff(M*np.sqrt(u))
    return U
for q in [2.0,3.0,4.0]:
    T=MapQ(q,4096); R0=Rdev(T,T.U0); base=T(T.U0)
    print('q=%.0f   (a = gap start as fraction of cell, g = gap width fraction)'%q)
    for g in [0.002,0.01,0.03,0.1,0.3]:
        row=[]
        for a in [0.05,0.4,0.7]:
            if a+g>0.98: continue
            U=gapstate(T,a,g); A,_=osc(T,U,R0)
            m=T(U); B,mb=osc(T,m,R0)
            # linear prediction: affine map applied to tiny-scaled perturbation
            eps=1e-3; ml=base+(T(T.U0+eps*(U-T.U0))-base)/eps; BL,_=osc(T,ml,R0)
            gp=(m<=1e-12).mean()
            row.append('a=%.2f: B/A=%.2f (lin %.2f) out-gapfrac %.3f'%(a,B/A,BL/A,gp))
        print('   g=%.3f  A~%.1e | '%(g,A)+' | '.join(row),flush=True)
