import time
from fastdi import mycielski_r
from shiftfrac import shift
from embed import embeds
def run(lbl,H,G):
    t=time.time(); print(f'{lbl} [G {G[0]}v]? {embeds(*H,*G)} ({time.time()-t:.1f}s)',flush=True)
for n in [4,5,6]:
    run(f'S({n+1},2) ⊆ M_3(M_3(S({n},2)))', shift(n+1,2), mycielski_r(*mycielski_r(*shift(n,2),3),3))
for n in [5,6]:
    run(f'S({n+1},3) ⊆ M_4(M_4(S({n},3)))', shift(n+1,3), mycielski_r(*mycielski_r(*shift(n,3),4),4))
for n in [4,5]:
    run(f'S({n+1},2) ⊆ M_3(M_3(M_3(S({n},2))))', shift(n+1,2), mycielski_r(*mycielski_r(*mycielski_r(*shift(n,2),3),3),3))
