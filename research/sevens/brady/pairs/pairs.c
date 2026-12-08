// Pair diagnostic.  Candidates: C = 765219T^3 - 91T, m_j = m0 + 5j - 540a^2 j - 2700aT j^2 - 4500T^2 j^3,
// n = C + Q(6a) + T*m0 with 1054000 T^3 <= n <= 1336000 T^3, T = 2^x 3^y, 0 <= a < 5T, m0 == 2,3 (mod 5).
// The valid pair = (member == 2 mod 4, member == 3 mod 4) among j = 0..3.
// For every eligible exception e <= X (from exc file) and every (T, a, j) making e such a member, report the partner
// and whether it is an exception (bitmap up to X; partners above X are tested by direct search).
// Usage: pairs X exc_file
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef long long ll; typedef __int128 LL;
static LL Q(LL x){ return (x*x*x-x)/6; }
static unsigned char*isexc;
static int represented(ll m){ // direct ordinary-representation test by 83x^2+91y^2+99z^2
  for(ll x=0;83*x*x<=m;x++) for(ll y=0;83*x*x+91*y*y<=m;y++){ ll r=m-83*x*x-91*y*y; if(r%99) continue; ll z=(ll)sqrtl((long double)(r/99)); while(z*z>r/99)z--; while((z+1)*(z+1)<=r/99)z++; if(99*z*z==r) return 1; }
  return 0; }
int main(int argc,char**argv){
  ll X=atoll(argv[1]); isexc=calloc(X+1,1);
  FILE*f=fopen(argv[2],"r"); ll e; int r4,r5; ll ne=0; ll*E=malloc(sizeof(ll)*400000);
  while(fscanf(f,"%lld %d %d",&e,&r4,&r5)==3){ isexc[e]=1; E[ne++]=e; }
  ll Ts[200]; int nT=0; for(ll p2=1;p2<=4096;p2*=2) for(ll p3=1;p2*p3<=4096;p3*=3) Ts[nT++]=p2*p3;
  ll pairs=0, both=0, beyond=0, beyond_rep=0, ctrl=0;
  for(ll i=0;i<ne;i++){ e=E[i];
    for(int t=0;t<nT;t++){ ll T=Ts[t]; if(!(781*T*T<e && e<571787*T*T)) continue; LL C=(LL)765219*T*T*T-91*T;
      for(ll a=0;a<5*T;a++) for(int j=0;j<4;j++){
        LL d=5*(LL)j-540*(LL)a*a*j-2700*(LL)a*T*j*j-4500*(LL)T*T*j*j*j;   // m_j - m0
        LL m0=(LL)e-d; if(m0%5!=2 && m0%5!=3) continue;
        LL n=C+Q(6*(LL)a)+(LL)T*m0; if(n<(LL)1054000*T*T*T || n>(LL)1336000*T*T*T) continue;
        int j2=(int)(((2-m0)%4+4)%4), j3=(int)(((3-m0)%4+4)%4); if(j!=j2 && j!=j3) continue;
        int k=(j==j2)?j3:j2; LL dk=5*(LL)k-540*(LL)a*a*k-2700*(LL)a*T*k*k-4500*(LL)T*T*k*k*k; LL p=m0+dk;
        pairs++;
        if(p<=X){ if(isexc[p]){ both++; printf("BOTH EXCEPTIONAL: n=%lld T=%lld a=%lld e=%lld partner=%lld\n",(ll)n,T,a,e,(ll)p); } }
        else { beyond++; if(represented((ll)p)) beyond_rep++; else printf("partner beyond X not represented: e=%lld partner=%lld\n",e,(ll)p); }
        if(e==689469562LL && ctrl<6){ ctrl++; printf("control pair: T=%lld a=%lld j=%d n=%lld m0=%lld e=689469562 (j=%d) partner m_%d=%lld (%s)\n",T,a,j,(ll)n,(ll)m0,j,k,(ll)p,
               p<=X? (isexc[p]?"exception":"represented") : (represented((ll)p)?"represented":"NOT represented")); }
      } } }
  printf("valid (T,a,j) data with an eligible exception e<=%lld as a pair member: %lld; partner also exceptional: %lld; partners > X tested directly: %lld (represented: %lld)\n",X,pairs,both,beyond,beyond_rep);
  return 0; }
