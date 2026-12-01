#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
// Check candidate family (c): n odd >= 3, p_n = 4n+1, 2n != q^a (q-1) for odd prime q, a >= 1  ==> m_n = p_n.
// Also measure how many n <= N each family covers.
int main(){ long N=1000000,L=400000000;
 uint32_t*phi=malloc((L+1)*4); for(long i=0;i<=L;i++)phi[i]=i;
 for(long i=2;i<=L;i++) if(phi[i]==(uint32_t)i) for(long j=i;j<=L;j+=i) phi[j]-=phi[j]/i;
 uint32_t*mk=malloc((L+1)*4); for(long i=0;i<=L;i++)mk[i]=0xFFFFFFFFu; for(long k=L;k>=1;k--) mk[phi[k]]=k;
 long fa=0,fb=0,fc=0,fcbad=0,eq=0, fd=0, fdbad=0;
 for(long n=2;n<=N;n++){ long p=-1; for(long v=n;v+1<=L;v+=n) if(phi[v+1]==(uint32_t)v){p=v+1;break;}
  uint32_t m=0xFFFFFFFFu; for(long v=n;v<=p-1;v+=n) if(mk[v]<m)m=mk[v]; int e=(m==(uint32_t)p); eq+=e;
  if(p==n+1) fa++;
  if((n&1) && p==2*n+1) fb++;
  if((n&1) && p==4*n+1){ // exception: 2n = q^a (q-1), a>=1, q odd prime
    int exc=0; for(long q=3;q*(q-1)<=2*n;q+=2){ if(phi[q]!=(uint32_t)(q-1)) continue; long t=q*(q-1); while(t<=2*n){ if(t==2*n) exc=1; t*=q; } }
    if(!exc){ fc++; if(!e) fcbad++; } }
  if((n&1)){ // general odd n: equality iff no k<p with phi(k) multiple of n
  }
 }
 printf("N=%ld eq=%ld  famA=%ld famB=%ld famC=%ld (C counterexamples %ld)\n",N,eq,fa,fb,fc,fcbad);
}
