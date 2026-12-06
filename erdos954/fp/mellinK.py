import sys; sys.path.insert(0,'.')
exec(open('lyap2.py').read().split("for q in [2.0")[0])
for q in [2.0,3.0,4.0]:
    T=MapQ(q,1024); KS=[0,1,2,3,4,6,8,12,16,24,32,48,64]
    R={K:[] for K in KS}; modal={}
    for U in seeds(T,40):
        for it in range(10):
            m=T(U); ca=mellin(T,U,64); cb=mellin(T,m,64)
            for K in KS:
                a=np.linalg.norm(ca[:K+1]); b=np.linalg.norm(cb[:K+1])
                if a>1e-3: R[K].append(b/a)
            for k in range(65):
                if abs(ca[k])>1e-3: modal.setdefault(k,[]).append(abs(cb[k])/abs(ca[k]))
            U=0.7*U+0.3*m
    print('q=%g  cumulative Mellin norm up to K:'%q)
    for K in KS:
        v=np.array(R[K]); print('   K=%2d  median %.3f  max %.3f  increases %d/%d'%(K,np.median(v),v.max(),(v>1).sum(),len(v)))
    print('   single-mode median ratio |c_k(TU)|/|c_k(U)| :',' '.join('%d:%.2f'%(k,np.median(modal[k])) for k in [0,1,2,3,4,6,8,12,16,24,32,48,64] if k in modal),flush=True)
