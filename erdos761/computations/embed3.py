import time
from fastdi import mycielski_r, C5
from shiftfrac import shift
from embed import embeds
def run(lbl,H,G):
    t=time.time(); print(f'{lbl}? {embeds(*H,*G)} ({time.time()-t:.1f}s)',flush=True)
for s,r in [(3,3),(3,4),(4,4),(2,3)]:
    for n in range(s+1,s+6):
        run(f'S({n+1},{s}) ⊆ M_{r}(S({n},{s}))', shift(n+1,s), mycielski_r(*shift(n,s),r))
