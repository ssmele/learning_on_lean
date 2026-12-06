import numpy as np
g=np.loadtxt('g36.txt',dtype=np.int64); a,gap,em,ep=g.T
x=ep.astype(float); score=em/np.maximum(x,1)**0.75
# top events per dyadic band
ev=[]
for k in range(20,36):
    m=np.where((x>=2**k)&(x<2**(k+1)))[0]
    top=m[np.argsort(-score[m])[:6]]
    ev+= [(int(ep[i]),int(em[i]),score[i]) for i in top]
ev.sort()
P=np.array([e[0] for e in ev],float)
for pos,E,s in ev[-24:]:
    # relation to earlier events: ratio to nearest event at about half, and best pair-sum match
    half=P[P<pos*0.6]
    rel=np.min(np.abs(half*2-pos))/pos
    best=min(abs(p+q-pos) for p in half for q in half)/pos
    print(pos,E,'%.3f'%s,' |2p-x|/x=%.4f'%rel,' |p+q-x|/x=%.5f'%best)
