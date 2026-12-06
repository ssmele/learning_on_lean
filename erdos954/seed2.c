// greedy continuation from a given prefix. usage: seed N prefix.txt stats.txt
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef uint64_t u64; typedef int64_t i64;
int main(int c,char**v){
  u64 N=strtoull(v[1],0,10); uint16_t*r=calloc(N+1,2); u64*a=malloc(8<<22); u64 K=0;
  FILE*fp=fopen(v[2],"r"); unsigned long long t; while(fscanf(fp,"%llu",&t)==1){a[K++]=t;} fclose(fp);
  for(u64 j=1;j<K;j++) for(u64 i=0;i<=j;i++){u64 s=a[i]+a[j]; if(s<=N) r[s]++;}
  FILE*fo=fopen(v[3],"w"); i64 S=0; u64 last=a[K-1]; i64 gm=0,mn=0;
  for(u64 n=1;n<=N;n++){ S+=r[n];
    if(n>last && S<(i64)n){ fprintf(fo,"%llu %llu %lld\n",(unsigned long long)last,(unsigned long long)(n-last),(long long)gm);
      a[K++]=n; for(u64 i=0;i<K;i++){u64 s=a[i]+n; if(s>N)break; r[s]++;} S+=1; last=n; gm=0; }
    i64 E=S-(i64)n; if(E>gm)gm=E; if(E<mn)mn=E; }
  FILE*ft=fopen(v[4],"wb"); fwrite(a,8,K,ft); fclose(ft); fprintf(stderr,"terms %llu minE %lld\n",(unsigned long long)K,(long long)mn);
}
