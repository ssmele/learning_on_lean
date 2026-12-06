import random, time, sys
from fastdi import mycielski_r, dicolour, C5
rs=[int(x) for x in sys.argv[1].split(',')]
n,E=5,C5
for i,r in enumerate(rs):
    n,E=mycielski_r(n,E,r); chi=4+i
    if chi<6: continue
    hits=0; T=6 if n<1000 else 3; t=time.time()
    for seed in range(T):
        rnd=random.Random(seed); arcs=[(a,b) if rnd.random()<.5 else (b,a) for a,b in E]
        if dicolour(n,arcs,2) is None: hits+=1
    print(f'GROW r={rs[:i+1]} n={n} m={len(E)} chi={chi}: {hits}/{T} random orientations need 3 colours ({time.time()-t:.0f}s)',flush=True)
