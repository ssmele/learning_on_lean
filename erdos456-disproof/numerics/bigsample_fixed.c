// Estimate the rate of m_n = p_n among odd n = P*s in [X, 2X] with P prime and P > b*s,
// sampled with the natural weighting, using the exact witness criterion:
//   witness  <=>  exists t = g*u (g | s, 1 <= u < b*?) with r = t*P + 1 prime and r * m_{s/gcd(s,t)} <= b*n.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
typedef unsigned long long u64; typedef __uint128_t u128;

static u64 mulmod(u64 a, u64 b, u64 m){ return (u128)a*b % m; }
static u64 powmod(u64 a, u64 e, u64 m){ u64 r=1; a%=m; while(e){ if(e&1) r=mulmod(r,a,m); a=mulmod(a,a,m); e>>=1;} return r; }
static int isprime(u64 n){
  if(n<2) return 0; static const u64 sp[]={2,3,5,7,11,13,17,19,23,29,31,37};
  for(int i=0;i<12;i++){ if(n%sp[i]==0) return n==sp[i]; }
  u64 d=n-1; int s=0; while(!(d&1)){d>>=1;s++;}
  for(int i=0;i<12;i++){ u64 a=sp[i]; u64 x=powmod(a,d,n); if(x==1||x==n-1) continue;
    int ok=0; for(int r=1;r<s;r++){ x=mulmod(x,x,n); if(x==n-1){ok=1;break;} } if(!ok) return 0; }
  return 1;
}
static u64 rng=88172645463325252ULL; static u64 xr(){ rng^=rng<<13; rng^=rng>>7; rng^=rng<<17; return rng; }
static double ur(){ return (xr()>>11)*(1.0/9007199254740992.0); }

static uint32_t *mtab; static long MT;
static long gcdl(long a,long b){ while(b){long t=a%b;a=b;b=t;} return a; }

int main(int argc,char**argv){
  double X = argc>1? atof(argv[1]) : 1e6; long samples = argc>2? atol(argv[2]) : 20000;
  MT = argc>3? atol(argv[3]) : 2000000;   // table of m_v for v <= MT
  long L = 40*MT + 1000;
  uint32_t*phi=malloc((L+1)*4); for(long i=0;i<=L;i++)phi[i]=i;
  for(long i=2;i<=L;i++) if(phi[i]==(uint32_t)i) for(long j=i;j<=L;j+=i) phi[j]-=phi[j]/i;
  uint32_t*mk=malloc((L+1)*4); for(long i=0;i<=L;i++)mk[i]=0xFFFFFFFFu; for(long k=L;k>=1;k--) mk[phi[k]]=k;
  mtab=malloc((MT+1)*4); mtab[1]=1;
  for(long v=2;v<=MT;v++){ uint32_t m=0xFFFFFFFFu; for(long w=v; w<=L; w+=v){ if(mk[w]<m) m=mk[w]; if((long)m<=w) break; } mtab[v]=m; }
  free(phi); free(mk);
  // sample s (odd, <= sqrt(2X)/?) with weight ~ 1/(s log(X/s)) restricted so P range is valid
  long Smax = (long)sqrt(X)/4; if(Smax>MT) Smax=MT;
  double *cw=malloc((Smax+1)*sizeof(double)); cw[0]=0;
  for(long s=1;s<=Smax;s++) cw[s]=cw[s-1]+((s&1)? 1.0/((double)s*log(X/(double)s)) : 0.0);
  long tot=0,eq=0,skipped=0; long totg[8]={0},eqg[8]={0}; // classes by smallest prime of s
  for(long it=0; it<samples; it++){
    long s;
    if(argc>4) s=atol(argv[4]); else { double z=ur()*cw[Smax]; long lo=1,hi=Smax; while(lo<hi){ long mid=(lo+hi)/2; if(cw[mid]<z) lo=mid+1; else hi=mid; } s=lo; }
    u64 Plo=(u64)(X/s), Phi=(u64)(2*X/s); u64 P; do { P = Plo + xr()%(Phi-Plo); } while(!isprime(P));
    u64 n=(u64)s*P; if(!(n&1)) { it--; continue; }
    u64 b=1; while(!isprime(b*n+1)) b++;
    if(P <= b*(u64)s){ skipped++; continue; }
    // witness search
    int wit=0;
    for(long g=1; g<=s && !wit; g++){ if(s%g) continue;
      for(u64 u=1; ; u++){ u64 t=(u64)g*u; long sp=s/gcdl(s,(long)(t%s==0? s: gcdl(s,(long)(t% (u64)s))));
        // s' = s / gcd(s,t)
        long gg=gcdl(s,(long)(t%(u64)s)); if(t%(u64)s==0) gg=s; sp=s/gg;
        u64 m = (sp<=MT)? mtab[sp] : 0xFFFFFFFFu;
        u128 r=(u128)t*P+1; if(r*m > (u128)b*n) break;
        if(sp==1) continue; // would be an earlier prime j n + 1, excluded by firstness
        if(isprime((u64)r)){ wit=1; break; }
      }
    }
    tot++; eq+=!wit;
    int cls = (s==1)?0: (s%3==0)?1: (s%5==0)?2: (s%7==0)?3: 4;
    totg[cls]++; eqg[cls]+=!wit;
  }
  printf("X=%.0e samples=%ld (skipped P<=b s: %ld)  rate(m=p | n=P s, P>bs) = %.4f\n", X, tot, skipped, (double)eq/tot);
  const char*nm[]={"s=1","3|s","5|s,3∤s","7|s,15∤s..","other s"};
  for(int c=0;c<5;c++) if(totg[c]) printf("   %-12s share %.3f  rate %.4f\n", nm[c], (double)totg[c]/tot, (double)eqg[c]/totg[c]);
  return 0;
}
