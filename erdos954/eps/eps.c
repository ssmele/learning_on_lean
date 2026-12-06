// weighted Rosen: m(n) terms at n, each weight eps; S(n)=eps^2*pairs(<=n)+eps*terms(<=n); minimal m with S(n)>=n
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
int main(int argc,char**argv){
  long N=atol(argv[1]); double eps=atof(argv[2]); FILE*out=fopen(argv[3],"w");
  float *r=calloc(N+1,sizeof(float));          // pair weight (in units of pairs, multiplicities) landing at n
  long cap=1<<22,np=0; long *pos=malloc(cap*sizeof(long)); int *mul=malloc(cap*sizeof(int));
  double S=0; long tot=0;
  // a0=0 with weight 1 is implicit via the eps*terms term (pair (0,a))
  for(long n=1;n<=N;n++){
    S+=eps*eps*r[n];
    double need=n-S; int m=0;
    if(need>0){ m=(int)ceil(need/eps-1e-12); }
    if(m>0){
      S+=eps*m; tot+=m;
      for(long i=0;i<np;i++){ long q=pos[i]+n; if(q<=N) r[q]+=(float)m*mul[i]; }
      if(2*n<=N) r[2*n]+=(float)m*(m+1)/2.0f;
      if(np==cap){cap*=2;pos=realloc(pos,cap*sizeof(long));mul=realloc(mul,cap*sizeof(int));}
      pos[np]=n; mul[np]=m; np++;
      fprintf(out,"%ld %d\n",n,m);
    }
  }
  fprintf(stderr,"eps=%g N=%ld positions=%ld terms=%ld S/N=%f\n",eps,N,np,tot,S/N);
  return 0;
}
