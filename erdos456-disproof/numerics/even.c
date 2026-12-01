#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(){ long N=1000000,L=400000000;
 uint32_t*phi=malloc((L+1)*4); for(long i=0;i<=L;i++)phi[i]=i;
 for(long i=2;i<=L;i++) if(phi[i]==(uint32_t)i) for(long j=i;j<=L;j+=i) phi[j]-=phi[j]/i;
 uint32_t*mk=malloc((L+1)*4); for(long i=0;i<=L;i++)mk[i]=0xFFFFFFFFu; for(long k=L;k>=1;k--) mk[phi[k]]=k;
 char*ppv=calloc(L+1,1);
 for(long q=2;q<=L;q++) if(phi[q]==(uint32_t)(q-1)){ long t=q-1; while(t<=L){ ppv[t]=1; if(t> L/q) break; t*=q; } }
 long rem2=0,rem0=0, m2=0, bad=0;
 for(long n=4;n<=N;n+=2){ long p=-1; for(long v=n;v+1<=L;v+=n) if(phi[v+1]==(uint32_t)v){p=v+1;break;}
  uint32_t m=0xFFFFFFFFu; for(long v=n;v<=p-1;v+=n) if(mk[v]<m)m=mk[v]; int e=(m==(uint32_t)p);
  long j=(p-1)/n; int old = (j==1 || (j==2&&mk[n]>2*n) || (j==3&&mk[n]>3*n&&mk[2*n]>3*n));
  if(!e || old) continue;
  if(n%4==2){ rem2++;
    int ok=1; for(long c=1;c<j;c+=2) if(ppv[c*n]){ok=0;break;}   // c odd: phi k = c n == 2 mod 4 -> prime power
    for(long c=2;c<j&&ok;c+=2) if(mk[c*n]<(uint32_t)p) ok=0;      // c even: direct
    if(ok) m2++; }
  else rem0++; }
 printf("uncovered equality cases: n=2 mod 4: %ld (master-2 would cover %ld), n=0 mod 4: %ld\n",rem2,m2,rem0);
}
