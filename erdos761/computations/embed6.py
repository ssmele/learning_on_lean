import time
from fastdi import mycielski_r
from shiftfrac import shift
from embed import embeds
for s,r,ns in [(5,3,[8,9]),(5,2,[8]),(6,4,[9,10]),(6,5,[9,10]),(3,2,[9,10]),(4,2,[10])]:
    for n in ns:
        H=shift(n+1,s); G=mycielski_r(*shift(n,s),r); t=time.time()
        print(f'EMB S({n+1},{s}) ⊆ M_{r}(S({n},{s}))? {embeds(*H,*G)} ({time.time()-t:.1f}s)',flush=True)
