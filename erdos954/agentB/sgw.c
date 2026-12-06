// constrained greedy: terms only allowed in windows [q^k, q^k(1+w)) for n<X1, free afterwards.
// usage: sgw N q w X1 out.bin   ; prints per dyadic band: terms, maxgap/x, maxE/x, minE/x, A/sqrt(8x/pi)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
typedef uint64_t u64; typedef int64_t i64;
int main(int c,char**v){
  u64 N=strtoull(v[1],0,10); double q=atof(v[2]), w=atof(v[3]); u64 X1=strtoull(v[4],0,10);
  uint16_t*r=calloc(N+1,2); u64 cap=1<<24; u64*a=malloc(8*cap); u64 K=0;
  a[K++]=0; a[K++]=1; r[1]=1; r[2]=1; // pairs (0,1),(1,1)
  i64 S=0; u64 last=1; double bg=0,bE=0,mE=0; u64 bt=0;
  double lq=log(q);
  for(u64 n=1;n<=N;n++){ S+=r[n];
    int allowed=1;
    if(n<X1 && n>4){ double L=log((double)n)/lq; double f=floor(L); double base=pow(q,f); allowed = ((double)n < base*(1+w)); }
    if(n>last && S<(i64)n && allowed){ double g=(double)(n-last)/n; if(g>bg)bg=g;
      a[K++]=n; for(u64 i=0;i<K;i++){u64 s=a[i]+n; if(s>N)break; if(r[s]==65535){fprintf(stderr,"ovf\n");return 2;} r[s]++;} S+=1; last=n; bt++; }
    i64 E=S-(i64)n; double e=(double)E/n; if(n>1&&e>bE)bE=e; if(e<mE)mE=e;
    if(((n+1)&n)==0){ int k=0; while((1ULL<<k)<=n)k++;
      if(n>=(1ULL<<8)) printf("%2d %8llu %.5f %.6f %.6f %.4f\n",k,(unsigned long long)bt,bg,bE,mE,(double)K/sqrt(8.0*n/3.141592653589793));
      bg=0;bE=0;mE=0;bt=0; }
  }
  FILE*fo=fopen(v[5],"wb"); fwrite(a,8,K,fo); fclose(fo);
}
