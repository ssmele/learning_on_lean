#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(){ long N=1000000,L=400000000;
 uint32_t*phi=malloc((L+1)*4); for(long i=0;i<=L;i++)phi[i]=i;
 for(long i=2;i<=L;i++) if(phi[i]==(uint32_t)i) for(long j=i;j<=L;j+=i) phi[j]-=phi[j]/i;
 uint32_t*mk=malloc((L+1)*4); for(long i=0;i<=L;i++)mk[i]=0xFFFFFFFFu; for(long k=L;k>=1;k--) mk[phi[k]]=k;
 long a=0,b=0,c=0,d=0,bad=0,eq=0;
 for(long n=3;n<=N;n++){ long p=-1; for(long v=n;v+1<=L;v+=n) if(phi[v+1]==(uint32_t)v){p=v+1;break;}
  uint32_t m=0xFFFFFFFFu; for(long v=n;v<=p-1;v+=n) if(mk[v]<m)m=mk[v]; int e=(m==(uint32_t)p); eq+=e;
  long j=(p-1)/n;
  if(j==1){a++;continue;}
  if((n&1)&&j==2){b++;continue;}
  if((n&1)&&j==4){ int exc=0; for(long q=3;q*(q-1)<=2*n;q+=2){ if(phi[q]!=(uint32_t)(q-1)) continue; long t=q*(q-1); while(t<=2*n){ if(t==2*n) exc=1; t*=q; } } if(!exc){c++;continue;} }
  if(j==2 && mk[n] > 2*n){ d++; if(!e) bad++; }
 }
 printf("eq=%ld  a=%ld b=%ld c=%ld d=%ld (d violations %ld) total=%ld (%.1f%% of n, %.1f%% of eq cases)\n",eq,a,b,c,d,bad,a+b+c+d,100.0*(a+b+c+d)/N,100.0*(a+b+c+d)/eq);
}
