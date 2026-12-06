// Windowed Rosen generator: memory O(L + K). Usage: gen2 N L terms.bin gaps.txt
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef uint64_t u64; typedef int64_t i64;
int main(int argc,char**argv){
  u64 N=strtoull(argv[1],0,10), L=strtoull(argv[2],0,10);
  uint16_t *r=malloc(L*2);
  u64 cap=1<<20,K=0; u64 *a=malloc(cap*8);
  FILE*ft=fopen(argv[3],"wb"); FILE*fg=fopen(argv[4],"w");
  a[K++]=0; a[K++]=1;
  i64 S=0; u64 last=1; i64 gmax=0; u64 gpos=0;
  for(u64 W=0; W<=N; W+=L){
    u64 H=W+L; // window [W,H)
    memset(r,0,L*2);
    // old pairs: j with a_j < W (all current terms are < W), i<=j
    u64 Kold=K;
    for(u64 j=1;j<Kold;j++){
      u64 aj=a[j];
      // a_i >= W-aj, a_i < H-aj, i<=j
      u64 lo = (W>aj)? W-aj : 0;
      if(lo>aj) continue;
      // binary search first i with a[i]>=lo
      u64 l=0,h=j+1; while(l<h){u64 m=(l+h)/2; if(a[m]<lo) l=m+1; else h=m;}
      for(u64 i=l;i<=j;i++){ u64 s=a[i]+aj; if(s>=H) break; r[s-W]++; }
    }
    if(W==0){ // pair (0,1) and (1,1) were counted above via j=1: yes (i=0,1). fine
    }
    u64 top = H<=N+1? H : N+1;
    for(u64 n=(W==0?1:W); n<top; n++){
      S+=r[n-W];
      if(S<(i64)n){
        fprintf(fg,"%llu %llu %lld %llu\n",(unsigned long long)last,(unsigned long long)(n-last),(long long)gmax,(unsigned long long)gpos);
        if(K+2>=cap){cap*=2;a=realloc(a,cap*8);}
        a[K++]=n;
        for(u64 i=0;i<K;i++){ u64 s=a[i]+n; if(s>=H) break; if(r[s-W]==65535){fprintf(stderr,"ovf\n");return 2;} r[s-W]++; }
        S+=0; // pair (0,n) added to r[n-W] after S already read: account now
        S+=1; last=n; gmax=0; gpos=n;
      }
      i64 E=S-(i64)n; if(E>gmax){gmax=E;gpos=n;}
    }
    fflush(fg); fprintf(stderr,"W=%llu K=%llu\n",(unsigned long long)W,(unsigned long long)K);
  }
  fwrite(a,8,K,ft); fclose(ft); fclose(fg);
  fprintf(stderr,"N=%llu terms=%llu S(N)=%lld\n",(unsigned long long)N,(unsigned long long)K,(long long)S);
}
