#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(){ long A=500000,N=1000000,L=400000000;
 uint32_t*phi=malloc((L+1)*4); for(long i=0;i<=L;i++)phi[i]=i;
 for(long i=2;i<=L;i++) if(phi[i]==(uint32_t)i) for(long j=i;j<=L;j+=i) phi[j]-=phi[j]/i;
 uint32_t*mk=malloc((L+1)*4); for(long i=0;i<=L;i++)mk[i]=0xFFFFFFFFu; for(long k=L;k>=1;k--) mk[phi[k]]=k;
 uint32_t*lpf=calloc(N+1,4); for(long i=2;i<=N;i++) if(!lpf[i]) for(long j=i;j<=N;j+=i) lpf[j]=i;
 long tot=0,eq=0;
 for(long n=A+1;n<=N;n+=2){ long p=-1; for(long v=n;v+1<=L;v+=n) if(phi[v+1]==(uint32_t)v){p=v+1;break;}
  long b=(p-1)/n; long P=lpf[n], s=n/P; if(P<=b*s) continue;
  uint32_t m=0xFFFFFFFFu; for(long v=n;v<=p-1;v+=n) if(mk[v]<m)m=mk[v];
  tot++; eq+=(m==(uint32_t)p); }
 printf("exact on odd n in (5e5,1e6], n=P s with P > b s: count %ld rate %.4f\n",tot,(double)eq/tot);
}
