#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(){ long N=200000,L=100000000;
 uint32_t*phi=malloc((L+1)*4); for(long i=0;i<=L;i++)phi[i]=i;
 for(long i=2;i<=L;i++) if(phi[i]==(uint32_t)i) for(long j=i;j<=L;j+=i) phi[j]-=phi[j]/i;
 uint32_t*mk=malloc((L+1)*4); for(long i=0;i<=L;i++)mk[i]=0xFFFFFFFFu; for(long k=L;k>=1;k--) mk[phi[k]]=k;
 long cnt[2][2]={{0}}; long jh[2][41]={{0}};
 for(long n=2;n<=N;n++){ long p=-1; for(long v=n;v+1<=L;v+=n) if(phi[v+1]==(uint32_t)v){p=v+1;break;}
  uint32_t m=0xFFFFFFFFu; for(long v=n;v<=p-1;v+=n) if(mk[v]<m)m=mk[v];
  int eq=(m==(uint32_t)p); int odd=n&1; cnt[odd][eq]++; long j=(p-1)/n; if(j>40)j=40; jh[eq][j]++; }
 printf("even n: eq %ld / %ld ; odd n: eq %ld / %ld\n",cnt[0][1],cnt[0][0]+cnt[0][1],cnt[1][1],cnt[1][0]+cnt[1][1]);
 printf("j=(p-1)/n histogram  [eq | neq]\n"); for(int j=1;j<=40;j++) printf("j=%d: %ld | %ld\n",j,jh[1][j],jh[0][j]);
}
