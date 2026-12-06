import sys; sys.path.insert(0,'.')
exec(open('gap1.py').read().split("for q in [2.0,3.0,4.0]")[0])
for q in [3.0,4.0]:
    T=MapQ(q,4096); U0=T.U0; R0=Rdev(T,U0); base=T(U0); R1=Rdev(T,base)
    print('q=%.0f'%q)
    for g in [0.03,0.1,0.2,0.3,0.45,0.6,0.75]:
        a=0.05; U=gapstate(T,a,g); A,_=osc(T,U,R0)
        m=T(U); eps=1e-3; ml=base+(T(U0+eps*(U-U0))-base)/eps
        neg=np.maximum(-ml,0).sum()/U0.sum(); mn=(ml/U0).min()
        B,_=osc(T,m,R1); BL,_=osc(T,ml,R1)
        # clip-and-conserve: zero negative bins, move their (negative) deficit forward as in greedy is complex; simple clip with mass renormalized
        mc=np.maximum(ml,0); mc*=ml.sum()/mc.sum(); BC,_=osc(T,mc,R1)
        print('   g=%.2f  min lin/U0=%+.2f  neg mass frac=%.3f | B/A greedy %.2f  linear %.2f  clip %.2f  out-gaps %.2f'%(g,mn,neg,B/A,BL/A,BC/A,(m<=1e-12).mean()),flush=True)
