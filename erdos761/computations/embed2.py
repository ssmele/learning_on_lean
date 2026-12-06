import time
from fastdi import mycielski_r
from shiftfrac import shift
from embed import embeds
for r in [2,3,4]:
    for n in range(3,9):
        nG,EG=mycielski_r(*shift(n,2),r)
        nH,EH=shift(n+1,2)
        t=time.time()
        print(f'r={r}: S({n+1},2) ⊆ M_{r}(S({n},2))? {embeds(nH,EH,nG,EG)} ({time.time()-t:.1f}s)',flush=True)
