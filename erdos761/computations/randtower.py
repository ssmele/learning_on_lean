import sys, random, time, importlib.util
spec=importlib.util.spec_from_file_location('d', sys.argv[1]); d=importlib.util.module_from_spec(spec); spec.loader.exec_module(d)
C5=[(i,(i+1)%5) for i in range(5)]
for r in [3,4]:
    n,E=5,C5
    for step in range(1,5):
        n,E=d.mycielski_r(n,E,r)
        chi=3+step
        if chi<6: continue
        hits=0; tries=3; t=time.time()
        for seed in range(tries):
            rnd=random.Random(seed)
            arcs=[(a,b) if rnd.random()<0.5 else (b,a) for (a,b) in E]
            if d.two_dicolour(n,arcs,2) is None: hits+=1
        print(f'RAND M_{r}^{step}(C5) n={n} m={len(E)} chi={chi}: {hits}/{tries} random orientations not 2-dicolourable ({time.time()-t:.0f}s)',flush=True)
