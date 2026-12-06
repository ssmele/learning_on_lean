import numpy as np,glob,re
runs=['rosen','atom','N2','N4','N8','N16','N32','q4','q8','q32','adm1','adm2','adm3','long','b_none','L1.05']
rows=[]
for tag in runs:
    fs=sorted(glob.glob('E_%s_*.npy'%tag),key=lambda f:int(f.split('_')[-1][:-4]))
    for o,f in enumerate(fs):
        if o<2: continue
        x,e=np.load(f); X=x[0]-(x[1]-x[0])/2; d=x[1]-x[0]
        pos=(e>0).astype(int); edges=np.diff(np.concatenate([[0],pos,[0]]))
        st=np.where(edges==1)[0]; en=np.where(edges==-1)[0]; g=(en-st)*d
        big=g[g>X/2**10]; Nc=len(big)
        if Nc<3: continue
        gn=big/(X/Nc)                       # normalized gap lengths
        Vo=(e*d).sum()/X**2                 # octave mean excess / X  (V-like)
        rows.append((tag,o,Nc,Vo,np.std(gn)/np.mean(gn),np.percentile(gn,90),big.sum()/X))
rows=np.array(rows,dtype=object)
Nc=rows[:,2].astype(float); Vo=rows[:,3].astype(float); cv=rows[:,4].astype(float); p90=rows[:,5].astype(float); cov=rows[:,6].astype(float)
p=np.polyfit(np.log(Nc),np.log(Vo),1)
res=np.log(Vo)-np.polyval(p,np.log(Nc))
print('octave-mean excess V_o ~ Nc^%.2f ; scatter (rms log) %.2f over %d octaves'%(p[0],np.std(res),len(rows)))
for tag in runs:
    m=rows[:,0]==tag
    if m.sum(): print('  %-6s resid mean %+.2f   CV(gap) %.2f  p90 %.2f  coverage %.2f'%(tag,res[m].mean(),cv[m].mean(),p90[m].mean(),cov[m].mean()))
np.save('manifold_rows.npy',rows)
