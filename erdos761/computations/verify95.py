import sys, ast, subprocess, importlib.util
spec=importlib.util.spec_from_file_location('d', sys.argv[1]); d=importlib.util.module_from_spec(spec); spec.loader.exec_module(d)
line=[l for l in open('local.log') if l.startswith('ARCS')][0]
arcs=ast.literal_eval(line[5:].strip())
C5=[(i,(i+1)%5) for i in range(5)]
n,E=5,C5
for _ in range(4): n,E=d.mycielski_r(n,E,2)
# check arcs orient exactly E
assert sorted(tuple(sorted(a)) for a in arcs)==sorted(E) and len(arcs)==len(E), 'arcs do not match graph'
print('graph n',n,'m',len(E),'orientation matches')
# encoding 2: boolean colour x_v; precedence booleans p_uv (u<v index) meaning u before v in class order
s=['(set-logic QF_UF)']
for v in range(n): s.append(f'(declare-const x{v} Bool)')
def P(u,v):
    return f'p{u}_{v}' if u<v else f'(not p{v}_{u})'
for u in range(n):
    for v in range(u+1,n): s.append(f'(declare-const p{u}_{v} Bool)')
# transitivity over all triples (order on all vertices; arcs within a class must go forward)
for u in range(n):
    for v in range(n):
        if v==u: continue
        for w in range(n):
            if w in (u,v): continue
            s.append(f'(assert (=> (and {P(u,v)} {P(v,w)}) {P(u,w)}))')
for (a,b) in arcs:
    s.append(f'(assert (=> (= x{a} x{b}) {P(a,b)}))')
s.append('(check-sat)')
out=subprocess.run(['z3','-in'],input='\n'.join(s),capture_output=True,text=True).stdout
print('encoding-2 result (unsat = not 2-dicolourable):',out.strip())
