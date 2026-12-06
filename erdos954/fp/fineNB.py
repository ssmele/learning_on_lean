import sys; sys.path.insert(0,'.')
exec(open("fine.py").read().split("for q in [3.0]:")[0])
q=3.0
for N in [16,64]:
    for NB in [2048,4096,8192,16384,32768]:
        T=MapQ(q,NB); U0=T.U0; R0=Rdev(T,U0); base=T(U0); R1=Rdev(T,base)
        U=nchunk(T,N,0.3); A,_=osc(T,U,R0); m=T(U); B,_=osc(T,m,R1)
        print('N=%d NB=%5d (bins/spacing %d): A=%.2e  B/A=%.3f  out-gaps %.2f'%(N,NB,NB//N,A,B/A,(m<=1e-12).mean()),flush=True)
