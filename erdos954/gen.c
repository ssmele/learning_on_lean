// Rosen sequence (a0=0) up to N; writes terms and per-gap stats.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(int argc,char**argv){
  uint64_t N=strtoull(argv[1],0,10);
  uint8_t *r=calloc(N+1,1); if(!r){perror("calloc");return 1;}
  uint64_t cap=1<<22,K=0; uint64_t *a=malloc(cap*8);
  FILE*ft=fopen(argv[2],"wb"); FILE*fg=fopen(argv[3],"w");
  // add element v
  #define ADD(v) do{ uint64_t _v=(v); a[K++]=_v; for(uint64_t _i=0;_i<K;_i++){uint64_t s=a[_i]+_v; if(s>N)break; if(r[s]==255){fprintf(stderr,"overflow\n");exit(2);} r[s]++;} }while(0)
  a[K++]=0; // a0=0 : pair (0,0) excluded, so nothing added
  ADD(1);
  int64_t S=0; uint64_t last=1; int64_t gmax=0; uint64_t gpos=0;
  for(uint64_t n=1;n<=N;n++){
    S+=r[n];
    if(S<(int64_t)n){ // n is the next term
      fprintf(fg,"%llu %llu %lld %llu\n",(unsigned long long)last,(unsigned long long)(n-last),(long long)gmax,(unsigned long long)gpos);
      ADD(n); if(K+2>=cap){cap*=2;a=realloc(a,cap*8);} S+=1; last=n; gmax=0; gpos=n;
    }
    int64_t E=S-(int64_t)n; if(E>gmax){gmax=E;gpos=n;}
  }
  fwrite(a,8,K,ft); fclose(ft); fclose(fg);
  fprintf(stderr,"N=%llu terms=%llu S(N)=%lld\n",(unsigned long long)N,(unsigned long long)K,(long long)S);
}
