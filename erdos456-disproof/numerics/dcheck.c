// Weighted average of d/m(d) over odd d in (x, 2x], weight w^omega(d) * d/phi(d), w = 1/2,
// split by whether the largest prime factor Q satisfies Q^2 > d log d ("rough") or not ("smooth").
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
int main(){
  long MT=20000000, L=40*MT;
  uint32_t*phi=malloc((L+1)*4); for(long i=0;i<=L;i++)phi[i]=i;
  for(long i=2;i<=L;i++) if(phi[i]==(uint32_t)i) for(long j=i;j<=L;j+=i) phi[j]-=phi[j]/i;
  uint32_t*mk=malloc((L+1)*4); for(long i=0;i<=L;i++)mk[i]=0xFFFFFFFFu; for(long k=L;k>=1;k--) mk[phi[k]]=k;
  uint32_t*mtab=malloc((MT+1)*4); mtab[1]=1;
  for(long v=2;v<=MT;v++){ uint32_t m=0xFFFFFFFFu; for(long w=v; w<=L; w+=v){ if(mk[w]<m) m=mk[w]; if((long)m<=w) break; } mtab[v]=m; }
  uint32_t*phis=malloc((MT+1)*4); for(long i=0;i<=MT;i++) phis[i]=phi[i];
  free(phi); free(mk);
  uint32_t*lpf=calloc(MT+1,4); unsigned char*om=calloc(MT+1,1);
  for(long i=2;i<=MT;i++) if(!lpf[i]) for(long j=i;j<=MT;j+=i){ lpf[j]=i; om[j]++; }
  double w=0.5;
  printf("x          logx   avg_all*logx  avg_rough*logx  avg_smooth*logx  smooth_share\n");
  for(long x=1000; 2*x<=MT; x*=4){
    double S=0,Sw=0,Sr=0,Swr=0,Ss=0,Sws=0;
    for(long d=x+1+(x%2==0); d<=2*x; d+=2){
      double wt=pow(w,om[d])*(double)d/phis[d];
      double r=(double)d/mtab[d];
      long Q=lpf[d]; int rough = (double)Q*Q > d*log((double)d);
      S+=wt*r; Sw+=wt; if(rough){Sr+=wt*r;Swr+=wt;} else {Ss+=wt*r;Sws+=wt;}
    }
    double lx=log((double)x);
    printf("%-10ld %5.2f   %8.3f       %8.3f        %8.3f        %.3f\n", x, lx, S/Sw*lx, Sr/Swr*lx, Ss/Sws*lx, Sws/Sw);
  }
}
