import subprocess, sys, time, importlib.util
spec=importlib.util.spec_from_file_location('d', sys.argv[1]); d=importlib.util.module_from_spec(spec); spec.loader.exec_module(d)
class Z3:
    def __init__(self):
        self.p=subprocess.Popen(['z3','-in'],stdin=subprocess.PIPE,stdout=subprocess.PIPE,text=True,bufsize=1)
        self.send('(set-option :produce-models true)')
    def send(self,s): self.p.stdin.write(s+'\n'); self.p.stdin.flush()
    def check(self):
        self.send('(check-sat)'); r=self.p.stdout.readline().strip(); return r
    def model(self,names):
        self.send('(get-value ('+' '.join(names)+'))')
        buf=''; depth=0
        while True:
            line=self.p.stdout.readline(); buf+=line
            depth+=line.count('(')-line.count(')')
            if depth<=0 and buf.strip(): break
        toks=buf.replace('(',' ').replace(')',' ').split()
        return {toks[i]:toks[i+1] for i in range(0,len(toks)-1,2)}
def search(n,E,maxit=20000,label="",k=2):
    eid={}
    for t,(a,b) in enumerate(E): eid[(a,b)]=(t,True); eid[(b,a)]=(t,False)
    M=Z3()
    for t in range(len(E)): M.send(f'(declare-const e{t} Bool)')
    names=[f'e{t}' for t in range(len(E))]
    t0=time.time()
    for it in range(maxit):
        r=M.check()
        if r=='unsat': return ('delta=2 (no orientation)',it,time.time()-t0)
        m=M.model(names)
        arcs=[(a,b) if m[f'e{t}']=='true' else (b,a) for t,(a,b) in enumerate(E)]
        col=d.two_dicolour(n,arcs,k)
        if col is None: return ('FOUND delta>=3',it,time.time()-t0,arcs)
        nbr={v:[] for v in range(n)}
        for (a,b) in E: nbr[a].append(b); nbr[b].append(a)
        W=[]
        for v in range(n):
            M.send(f'(declare-const w{it}_{v} Bool)'); W.append(f'w{it}_{v}')
        M.send('(assert (or '+' '.join(W)+'))')
        for v in range(n):
            opts=[]
            for u in nbr[v]:
                if col[u]==col[v]:
                    t,fw=eid[(v,u)]
                    lit=f'e{t}' if fw else f'(not e{t})'
                    opts.append(f'(and w{it}_{u} {lit})')
            M.send(f'(assert (=> w{it}_{v} (or false '+' '.join(opts)+')))')
    return ('maxit',)
if __name__=='__main__':
    C5=[(i,(i+1)%5) for i in range(5)]
    n1,E1=d.mycielski_r(5,C5,2); n,E=d.mycielski_r(n1,E1,2)
    print('check M2M2C5',search(n,E)[:3],flush=True)
