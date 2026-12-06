// Rosen to N; output per block of length B: sum E(n), sum n*E(n) (double)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef uint64_t u64; typedef int64_t i64;
int main(int c,char**v){ u64 N=strtoull(v[1],0,10), B=strtoull(v[2],0,10); uint8_t*r=calloc(N+1,1); u64*a=malloc(8<<22); u64 K=0;
 a[K++]=0; a[K++]=1; r[1]=1; r[2]=1; i64 S=0; u64 last=1; double s0=0; FILE*f=fopen(v[3],"wb");
 for(u64 n=1;n<=N;n++){ S+=r[n];
  if(n>last && S<(i64)n){ a[K++]=n; for(u64 i=0;i<K;i++){u64 s=a[i]+n; if(s>N)break; r[s]++;} S+=1; last=n;}
  s0+=(double)(S-(i64)n);
  if(n%B==B-1){ fwrite(&s0,8,1,f); s0=0; } }
 fclose(f); }
