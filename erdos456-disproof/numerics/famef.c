#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int pp(uint32_t*phi,long n){ for(long q=3;q*(q-1)<=2*n;q+=2){ if(phi[q]!=(uint32_t)(q-1)) continue; long t=q*(q-1); while(t<=2*n){ if(t==2*n) return 1; t*=q; } } return 0; }
int main(){ long N=1000000,L=400000000;
 uint32_t*phi=malloc((L+1)*4); for(long i=0;i<=L;i++)phi[i]=i;
 for(long i=2;i<=L;i++) if(phi[i]==(uint32_t)i) for(long j=i;j<=L;j+=i) phi[j]-=phi[j]/i;
 uint32_t*mk=malloc((L+1)*4); for(long i=0;i<=L;i++)mk[i]=0xFFFFFFFFu; for(long k=L;k>=1;k--) mk[phi[k]]=k;
 long A=0,B=0,C=0,D=0,E=0,F=0,bad=0,eq=0;
 for(long n=3;n<=N;n++){ long p=-1; for(long v=n;v+1<=L;v+=n) if(phi[v+1]==(uint32_t)v){p=v+1;break;}
  uint32_t m=0xFFFFFFFFu; for(long v=n;v<=p-1;v+=n) if(mk[v]<m)m=mk[v]; int e=(m==(uint32_t)p); eq+=e;
  long j=(p-1)/n; int odd=n&1; int hit=0;
  if(j==1){A++;hit=1;}
  else if(odd&&j==2){B++;hit=1;}
  else if(odd&&j==4&&!pp(phi,n)){C++;hit=1;}
  else if(j==2&&mk[n]>2*n){D++;hit=1;}
  else if(j==3&&mk[n]>3*n&&mk[2*n]>3*n){E++;hit=1;}
  else if(odd&&j==6&&!pp(phi,n)&&mk[4*n]>6*n){F++;hit=1;}
  if(hit&&!e) bad++; }
 long T=A+B+C+D+E+F;
 printf("a=%ld b=%ld c=%ld d=%ld e=%ld f=%ld  violations=%ld\ntotal=%ld = %.1f%% of all n, %.1f%% of the %ld equality cases\n",A,B,C,D,E,F,bad,T,100.0*T/N,100.0*T/eq,eq);
}
