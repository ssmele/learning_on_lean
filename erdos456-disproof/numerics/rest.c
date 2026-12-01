#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(){ long N=1000000,L=400000000;
 uint32_t*phi=malloc((L+1)*4); for(long i=0;i<=L;i++)phi[i]=i;
 for(long i=2;i<=L;i++) if(phi[i]==(uint32_t)i) for(long j=i;j<=L;j+=i) phi[j]-=phi[j]/i;
 uint32_t*mk=malloc((L+1)*4); for(long i=0;i<=L;i++)mk[i]=0xFFFFFFFFu; for(long k=L;k>=1;k--) mk[phi[k]]=k;
 long tab[2][13][2]={{{0}}}; long covered=0, eqs=0;
 for(long n=3;n<=N;n++){ long p=-1; for(long v=n;v+1<=L;v+=n) if(phi[v+1]==(uint32_t)v){p=v+1;break;}
  uint32_t m=0xFFFFFFFFu; for(long v=n;v<=p-1;v+=n) if(mk[v]<m)m=mk[v]; int e=(m==(uint32_t)p);
  long j=(p-1)/n; int odd=n&1; int cov = (j==1) || (odd && j<=4);
  if(e){eqs++; if(cov) covered++;}
  if(!cov){ long jj=j>12?12:j; tab[odd][jj][e]++; } }
 printf("eq=%ld covered-by-abc(any j<=4 odd or j=1)=%ld\n",eqs,covered);
 for(int o=0;o<2;o++){ printf("%s n, uncovered: j: eq / neq\n",o?"odd":"even"); for(int j=1;j<=12;j++) if(tab[o][j][0]+tab[o][j][1]) printf("  j=%d%s: %ld / %ld\n",j,j==12?"+":"",tab[o][j][1],tab[o][j][0]); }
}
