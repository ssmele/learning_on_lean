import sys, time
from fastdi import search, mycielski_r, K, C5
name=sys.argv[1]
def tower(r,steps,base=(5,C5)):
    n,E=base
    for _ in range(steps): n,E=mycielski_r(n,E,r)
    return n,E
cases={
 'M3M2C5_chi5': (lambda: mycielski_r(*mycielski_r(5,C5,2),3), 2),
 'M3M3C5_chi5': (lambda: mycielski_r(*mycielski_r(5,C5,3),3), 2),
 'M2^3C5_chi6': (lambda: tower(2,3), 2),
 'M3^3C5_chi6': (lambda: tower(3,3), 2),
 'M4^3C5_chi6': (lambda: tower(4,3), 2),
 'M2^4C5_chi7': (lambda: tower(2,4), 2),
 'M2K10_chi11_k3': (lambda: mycielski_r(10,K(10),2), 3),
 'M2M2K7_chi9_k3': (lambda: mycielski_r(*mycielski_r(7,K(7),2),2), 3),
}
f,k=cases[name]; n,E=f()
t=time.time(); r=search(n,E,k=k)
print(f'RESULT {name} n={n} m={len(E)} k={k}: {r[0]} rounds={r[1]} {time.time()-t:.1f}s',flush=True)
if r[0].startswith('FOUND'): print('ARCS',name,r[3],flush=True)
