import numpy as np,sys
def maxcoh(a,lo,hi,qmin):
    b=a[(a>=lo)&(a<hi)]; n=len(b)
    nb=1
    while (hi-lo)/nb > qmin/8: nb*=2
    nb=min(nb,1<<24)
    h=np.bincount(((b-lo)*nb//(hi-lo)).astype(np.int64),minlength=nb).astype(float)
    F=np.abs(np.fft.rfft(h))/n; f=np.arange(len(F))/(hi-lo)
    m=(f>=16/(hi-lo))&(f<=1/qmin); i=np.argmax(F*m)
    return n,F[i],1/f[i]
for name,fn,pre in [('lattice seed <3.5e6','seedT3000.bin',3.5e6),('Rosen','t36.bin',0)]:
    a=np.fromfile(fn,dtype=np.uint64).astype(np.int64)
    print('==',name,'  band: n, max coherence over Q in [X^0.4, X/16], argmax Q, coherence*sqrt(n) (random ~1-2)')
    for k in range(21,31):
        lo,hi=2**k,2**(k+1)
        n,c,Q=maxcoh(a,lo,hi,lo**0.4)
        print('2^%d %6d  %.3f  Q=%9.0f  %6.1f'%(k,n,c,Q,c*np.sqrt(n)))
