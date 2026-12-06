import sys,math
q=float(sys.argv[1]); X0=float(sys.argv[2]); d=float(sys.argv[3]); out=sys.argv[4]
c=math.sqrt(2*q)*(1-q**-0.5)
S=set([0,1])
k=1
while q**k<=X0:
    m=max(1,round(c*q**(k/2))); p=q**k
    for i in range(m): S.add(int(p+i*d*max(1,1)))
    k+=1
open(out,'w').write('\n'.join(map(str,sorted(S))))
print(len(S),max(S))
