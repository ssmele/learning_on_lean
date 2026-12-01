#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(){ long N=1000000,L=400000000;
 uint32_t*phi=malloc((L+1)*4); for(long i=0;i<=L;i++)phi[i]=i;
 for(long i=2;i<=L;i++) if(phi[i]==(uint32_t)i) for(long j=i;j<=L;j+=i) phi[j]-=phi[j]/i;
 uint32_t*mk=malloc((L+1)*4); for(long i=0;i<=L;i++)mk[i]=0xFFFFFFFFu; for(long k=L;k>=1;k--) mk[phi[k]]=k;
 uint32_t*lpf=calloc(N+1,4); for(long i=2;i<=N;i++) if(!lpf[i]) for(long j=i;j<=N;j+=i) lpf[j]=i;
 int pr[]={3,5,7,11,13}; long tot[64][4]={{0}}, eq[64][4]={{0}}; long totLarge[4]={0},eqLarge[4]={0};
 for(long n=3;n<=N;n+=2){ long p=-1; for(long v=n;v+1<=L;v+=n) if(phi[v+1]==(uint32_t)v){p=v+1;break;}
  uint32_t m=0xFFFFFFFFu; for(long v=n;v<=p-1;v+=n) if(mk[v]<m)m=mk[v]; int e=(m==(uint32_t)p);
  long P=lpf[n]; if(P*P<=n) continue; long s=n/P;
  int bin = n<10000?0: n<100000?1: n<500000?2:3;
  int mask=0; for(int i=0;i<5;i++) if(s%pr[i]==0) mask|=1<<i;
  tot[mask][bin]++; eq[mask][bin]+=e;
 }
 printf("small part g of s=n/P (odd n, P>sqrt n)   n<1e4    1e4-1e5  1e5-5e5  5e5-1e6\n");
 for(int mk2=0;mk2<32;mk2++){ long g=1; for(int i=0;i<5;i++) if(mk2>>i&1) g*=pr[i];
  if(tot[mk2][3]<200) continue;
  printf("g=%-6ld                                ",g);
  for(int b=0;b<4;b++) if(tot[mk2][b]>=50) printf(" %6.1f%% ",100.0*eq[mk2][b]/tot[mk2][b]); else printf("    -    ");
  printf("  (count %ld)\n",tot[mk2][3]); }
}
