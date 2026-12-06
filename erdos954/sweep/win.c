// forced-window greedy for all n: terms only in [q^k, q^k(1+w)). Prints min E/x and max E/x over [N/16,N].
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
typedef uint64_t u64; typedef int64_t i64;
static uint16_t r[1u<<24|1]; static u64 a[1<<20];
int main(int c,char**v){ u64 N=1u<<24; double lq=log(atof(v[1])), w=atof(v[2]);
 for(int qi=0;qi<1;qi++){}
 u64 K=0; a[K++]=0; a[K++]=1; r[1]=1; r[2]=1; i64 S=0; u64 last=1; double mn=0,mx=0;
 for(u64 n=1;n<=N;n++){ S+=r[n]; int ok=1;
  if(n>4){ double L=log((double)n)/lq; ok = (double)n < exp(floor(L)*lq)*(1+w); }
  if(n>last && S<(i64)n && ok){ a[K++]=n; for(u64 i=0;i<K;i++){u64 s=a[i]+n; if(s>N)break; r[s]++;} S+=1; last=n; }
  if(n>=N/16){ double e=(double)(S-(i64)n)/n; if(e<mn)mn=e; if(e>mx)mx=e; } }
 printf("%s %s %.5f %.5f\n",v[1],v[2],mn,mx); }
