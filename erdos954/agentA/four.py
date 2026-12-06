import numpy as np
a=np.fromfile('../t36.bin',dtype=np.uint64).astype(np.int64)
for lgN,lgB in [(36,11),(32,7),(28,3)]:
    N=2**lgN; B=2**lgB; t=a[(a<N)&(a>=N//4)]  # dyadic-ish block [N/4,N)
    M=N//B; h=np.bincount(t//B,minlength=M).astype(float)
    F=np.fft.rfft(h,n=2*M); P=np.abs(F)**2/len(t)
    # frequency index k -> theta = k/(2M*B) per unit
    k=np.arange(len(P)); P[:4]=0
    top=np.argsort(-P)[:12]
    print('N=2^%d terms %d  mean P %.2f'%(lgN,len(t),P[4:].mean()))
    for i in sorted(top): print('  period %.4g  P/A=%.3g  |F|/A=%.3f'%(2*M*B/i,P[i],np.sqrt(P[i]*len(t))/len(t)))
