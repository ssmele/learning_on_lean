import sys; sys.path.insert(0,'.')
exec(open("fine.py").read().split("for q in [3.0]:")[0])
q=3.0
for N,NBs in [(128,[16384,32768,65536]),(256,[32768,65536])]:
    for NB in NBs:
        T=MapQ(q,NB); U0=T.U0; R0=Rdev(T,U0); base=T(U0); R1=Rdev(T,base)
        U=nchunk(T,N,0.3); A,_=osc(T,U,R0); m=T(U); B,_=osc(T,m,R1)
        print('N=%d NB=%5d (bins/spacing %d): A=%.2e  B/A=%.3f'%(N,NB,NB//N,A,B/A),flush=True)
