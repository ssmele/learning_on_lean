// Rosen to N; Abel means A_k=(1-z)^2 sum E(n) z^n, z=1-2^-k; also windowed L2: sum E(n)/n^2 per dyadic block
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
typedef uint64_t u64; typedef int64_t i64;
int main(int c,char**v){ u64 N=strtoull(v[1],0,10); uint8_t*r=calloc(N+1,1); u64*a=malloc(8<<22); u64 K=0;
 a[K++]=0; a[K++]=1; r[1]=1; r[2]=1; i64 S=0; u64 last=1;
 int KM=40; double A[40]={0}, zz[40], zp[40]; for(int k=0;k<KM;k++){zz[k]=1-ldexp(1,-k); zp[k]=1;}
 double blk=0;
 for(u64 n=1;n<=N;n++){ S+=r[n];
  if(n>last && S<(i64)n){ a[K++]=n; for(u64 i=0;i<K;i++){u64 s=a[i]+n; if(s>N)break; r[s]++;} S+=1; last=n;}
  i64 E=S-(i64)n; for(int k=4;k<KM;k++){ zp[k]*=zz[k]; if(zp[k]>1e-30) A[k]+=E*zp[k]; }
  blk+=(double)E/((double)n*n);
  if(((n+1)&n)==0){int k=0; while((1ULL<<k)<=n)k++; printf("blk %d %.4e\n",k,blk); blk=0;}
 }
 for(int k=4;k<KM;k++) if(ldexp(1,k)*40<N) printf("abel %d %.4e  1/sqrt=%.1f\n",k,A[k]*ldexp(1,-2*k), 1/sqrt(A[k]*ldexp(1,-2*k)));
}
