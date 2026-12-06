import sys,time; sys.path.insert(0,'.')
exec(open('bigN.py').read().split("q=3.0")[0])
def ngaps(U,NB):
    z=(U<=1e-12).astype(int); dd=np.diff(np.concatenate([[0],z,[0]])); s=np.where(dd==1)[0]; e=np.where(dd==-1)[0]; return len(s)
q=3.0
for N in [8,16,32,64,128,256]:
    for NB in [N*128 if N*128>=8192 else 8192, N*256 if N*256>=16384 else 16384]:
        T=MapQ(q,NB); U=nchunk(T,N,0.3); traj=[]
        for it in range(200):
            f=(U>1e-12).mean(); traj.append((ngaps(U,NB),f))
            if f>0.99: break
            U=0.7*U+0.3*T(U)
        g=[t[0] for t in traj]
        print('N=%3d NB=%6d: steps to 99%% filled = %3d | gap-count path %s'%(N,NB,it,' '.join(str(x) for x in g[::max(1,len(g)//8)])),flush=True)
