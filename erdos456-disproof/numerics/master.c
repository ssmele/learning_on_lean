#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
int main(){ long N=1000000,L=400000000;
 uint32_t*phi=malloc((L+1)*4); for(long i=0;i<=L;i++)phi[i]=i;
 for(long i=2;i<=L;i++) if(phi[i]==(uint32_t)i) for(long j=i;j<=L;j+=i) phi[j]-=phi[j]/i;
 uint32_t*mk=malloc((L+1)*4); for(long i=0;i<=L;i++)mk[i]=0xFFFFFFFFu; for(long k=L;k>=1;k--) mk[phi[k]]=k;
 char*ppv=calloc(L+1,1); // ppv[V]=1 iff V = q^a (q-1), q prime, a>=0
 for(long q=2;q<=L;q++) if(phi[q]==(uint32_t)(q-1)){ long t=q-1; while(t<=L){ ppv[t]=1; if(t> L/q) break; t*=q; } }
 long oddeq=0, master=0, bad=0, evencov=0, eqall=0;
 for(long n=3;n<=N;n++){ long p=-1; for(long v=n;v+1<=L;v+=n) if(phi[v+1]==(uint32_t)v){p=v+1;break;}
  uint32_t m=0xFFFFFFFFu; for(long v=n;v<=p-1;v+=n) if(mk[v]<m)m=mk[v]; int e=(m==(uint32_t)p); eqall+=e;
  long j=(p-1)/n;
  if(n&1){ if(e) oddeq++;
    int ok=1; for(long c=1;2*c<j;c+=2) if(ppv[2*c*n]){ok=0;break;}
    if(ok){ // h4: no k<p with phi k = c n, 4|c, c<j
      for(long c=4;c<j && ok;c+=4) if(mk[c*n] < (uint32_t)p) ok=0; }
    if(ok){ master++; if(!e) bad++; } }
  else { if(j==1 || (j==2&&mk[n]>2*n) || (j==3&&mk[n]>3*n&&mk[2*n]>3*n)) evencov++; }
 }
 printf("odd n: equality cases %ld, covered by master theorem %ld (%.1f%%), violations %ld\n",oddeq,master,100.0*master/oddeq,bad);
 printf("all families: %ld of %ld equality cases (%.1f%%), %.1f%% of all n\n",master+evencov,eqall,100.0*(master+evencov)/eqall,100.0*(master+evencov)/N);
}
