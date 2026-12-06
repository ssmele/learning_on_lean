// greedy Rosen continuation from prefix; prints per-dyadic-band stats.
// usage: sg N prefix.txt out.bin
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
typedef uint64_t u64; typedef int64_t i64;
int main(int c,char**v){
  u64 N=strtoull(v[1],0,10); uint16_t*r=calloc(N+1,2); u64 cap=1<<24; u64*a=malloc(8*cap); u64 K=0;
  FILE*fp=fopen(v[2],"r"); unsigned long long t; while(fscanf(fp,"%llu",&t)==1){a[K++]=t;} fclose(fp);
  for(u64 j=1;j<K;j++) for(u64 i=0;i<=j;i++){u64 s=a[i]+a[j]; if(s<=N) r[s]++;}
  i64 S=0; u64 last=a[K-1]; 
  int band=-1; double bg=0,bE=0; u64 bt=0; u64 K0=K;
  printf("# band  terms  maxgap/x  maxE/x  A(2^k)/sqrt(8x/pi)\n");
  for(u64 n=1;n<=N;n++){ S+=r[n];
    if(n>last && S<(i64)n){ double g=(double)(n-last)/n; if(g>bg)bg=g;
      a[K++]=n; for(u64 i=0;i<K;i++){u64 s=a[i]+n; if(s>N)break; if(r[s]==65535){fprintf(stderr,"ovf\n");return 2;} r[s]++;} S+=1; last=n; bt++; }
    i64 E=S-(i64)n; if(n>1 && (double)E/n>bE) bE=(double)E/n;
    if(((n+1)&n)==0){ // n=2^k-1
      int k=0; while((1ULL<<k)<=n)k++;
      if(n>=(1ULL<<10)) printf("%2d %8llu %.5f %.6f %.4f\n",k,(unsigned long long)bt,bg,bE,(double)K/sqrt(8.0*n/3.141592653589793));
      bg=0;bE=0;bt=0; }
  }
  FILE*fo=fopen(v[3],"wb"); fwrite(a,8,K,fo); fclose(fo);
  fprintf(stderr,"terms %llu (seed %llu)\n",(unsigned long long)K,(unsigned long long)K0);
}
