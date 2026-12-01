#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
// Equality rate m_n = p_n by structural class of n, across dyadic ranges.
int main(){ long N=1000000,L=400000000;
 uint32_t*phi=malloc((L+1)*4); for(long i=0;i<=L;i++)phi[i]=i;
 for(long i=2;i<=L;i++) if(phi[i]==(uint32_t)i) for(long j=i;j<=L;j+=i) phi[j]-=phi[j]/i;
 uint32_t*mk=malloc((L+1)*4); for(long i=0;i<=L;i++)mk[i]=0xFFFFFFFFu; for(long k=L;k>=1;k--) mk[phi[k]]=k;
 // largest prime factor via sieve on n <= N
 uint32_t*lpf=calloc(N+1,4); for(long i=2;i<=N;i++) if(!lpf[i]) for(long j=i;j<=N;j+=i) lpf[j]=i;
 const char*names[]={"n prime","n=3P (P>sqrt n)","n=5P","n=3*5*P","n=PQ (Q>100 prime)","all odd n"};
 long tot[6][12]={{0}}, eq[6][12]={{0}};
 for(long n=3;n<=N;n++){ long p=-1; for(long v=n;v+1<=L;v+=n) if(phi[v+1]==(uint32_t)v){p=v+1;break;}
  uint32_t m=0xFFFFFFFFu; for(long v=n;v<=p-1;v+=n) if(mk[v]<m)m=mk[v]; int e=(m==(uint32_t)p);
  int bin=0; for(long t=n;t>=2000;t/=2) bin++; if(bin>11)bin=11;
  long P=lpf[n], s=n/P; int cls=-1;
  if(!(n&1)) continue;
  tot[5][bin]++; eq[5][bin]+=e;
  if(s==1) cls=0; else if(P*P>n){ if(s==3)cls=1; else if(s==5)cls=2; else if(s==15)cls=3; else if(lpf[s]==s && s>100) cls=4; }
  if(cls>=0){tot[cls][bin]++; eq[cls][bin]+=e;}
 }
 printf("%-22s","range n in [2000*2^k ...]"); for(int b=0;b<12;b++) printf(" k=%-4d",b); printf("\n");
 for(int c=0;c<6;c++){ printf("%-22s",names[c]); for(int b=0;b<12;b++) if(tot[c][b]>=30) printf(" %5.1f%%",100.0*eq[c][b]/tot[c][b]); else printf("    -  "); printf("\n"); }
}
