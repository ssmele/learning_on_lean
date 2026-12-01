// Distribution of Phi(s) = sum_{d | s, d > 1} d / m(d) over odd s <= Y, log-weighted (weight 1/s),
// for increasing Y. Tightness predicts: mean grows slowly, upper quantiles stay bounded.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
static uint32_t *mtab;
static int cmpd(const void*a,const void*b){ double x=*(double*)a,y=*(double*)b; return x<y?-1:x>y; }
int main(){
  long MT=20000000, L=40*MT;  // m(d) table for d <= 2e7
  uint32_t*phi=malloc((L+1)*4); for(long i=0;i<=L;i++)phi[i]=i;
  for(long i=2;i<=L;i++) if(phi[i]==(uint32_t)i) for(long j=i;j<=L;j+=i) phi[j]-=phi[j]/i;
  uint32_t*mk=malloc((L+1)*4); for(long i=0;i<=L;i++)mk[i]=0xFFFFFFFFu; for(long k=L;k>=1;k--) mk[phi[k]]=k;
  mtab=malloc((MT+1)*4); mtab[1]=1;
  for(long v=2;v<=MT;v++){ uint32_t m=0xFFFFFFFFu; for(long w=v; w<=L; w+=v){ if(mk[w]<m) m=mk[w]; if((long)m<=w) break; } mtab[v]=m; }
  free(phi); free(mk);
  // Phi(s) for all odd s <= MT via divisor sieve: add d/m(d) to multiples of d
  float *Phi=calloc(MT+1,sizeof(float));
  for(long d=3; d<=MT; d+=2){ float w=(float)d/(float)mtab[d]; for(long s=d; s<=MT; s+=2*d) Phi[s]+=w; }
  long Ys[]={10000,100000,1000000,10000000,20000000};
  for(int yi=0; yi<5; yi++){ long Y=Ys[yi];
    // log-weighted sample: sample s with prob ∝ 1/s among odd s ≤ Y via inverse CDF on log scale
    int NS=200000; double *v=malloc(NS*sizeof(double)); double mean=0;
    unsigned long long r=88172645463325252ULL;
    for(int i=0;i<NS;i++){ r^=r<<13; r^=r>>7; r^=r<<17; double u=(r>>11)*(1.0/9007199254740992.0);
      long s=(long)exp(u*log((double)Y)); if(s<1)s=1; if(!(s&1)) s+= (s<Y?1:-1); if(s>Y)s=Y-((Y&1)?0:1);
      v[i]=Phi[s]; mean+=v[i]; }
    mean/=NS; qsort(v,NS,sizeof(double),cmpd);
    printf("Y=%-9ld mean %.3f | median %.3f  75%% %.3f  90%% %.3f  95%% %.3f  99%% %.3f\n",
      Y, mean, v[NS/2], v[NS*3/4], v[NS*9/10], v[NS*95/100], v[NS*99/100]);
    long c1=0,c2=0; for(int i=0;i<NS;i++){ if(v[i]>1) c1++; if(v[i]>2) c2++; }
    printf("            P(Phi>1) = %.4f   P(Phi>2) = %.4f\n", (double)c1/NS, (double)c2/NS);
    free(v);
  }
}
