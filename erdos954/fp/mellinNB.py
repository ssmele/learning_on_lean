import sys; sys.path.insert(0,'.')
exec(open('lyap2.py').read().split("for q in [2.0")[0])
q=2.0
for NB in [1024,4096]:
    T=MapQ(q,NB); modal={}
    rng.bit_generator.state=np.random.default_rng(11).bit_generator.state
    for U in seeds(T,15):
        for it in range(8):
            m=T(U); ca=mellin(T,U,96); cb=mellin(T,m,96)
            for k in range(97):
                if abs(ca[k])>1e-3: modal.setdefault(k,[]).append(abs(cb[k])/abs(ca[k]))
            U=0.7*U+0.3*m
    print('NB=%d  median |c_k(TU)|/|c_k(U)|:'%NB,' '.join('%d:%.2f'%(k,np.median(modal[k])) for k in [1,4,8,16,24,32,48,64,80,96] if k in modal),flush=True)
