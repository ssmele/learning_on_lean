import time
from fastdi import mycielski_r
from shiftfrac import shift
from embed import embeds
for s,r in [(3,2),(4,2),(4,3),(5,4)]:
    for n in range(s+1,s+5):
        H=shift(n+1,s); G=mycielski_r(*shift(n,s),r); t=time.time()
        print(f'EMB S({n+1},{s}) ⊆ M_{r}(S({n},{s}))? {embeds(*H,*G)} ({time.time()-t:.1f}s)',flush=True)
