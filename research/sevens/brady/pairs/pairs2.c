// Aggregated pair diagnostic (see pairs.c for definitions).
// Phase 1: for every eligible exception e <= X and every valid (T,a,j) with e a pair member, record n if the partner is
//          also an exception (partners > X are counted separately and tested directly).
// Phase 2: for each recorded n, test ALL its valid pairs (every T with n in [1054000T^3,1336000T^3], every a = a0 + kT,
//          k = 0..4, with m0 == 2,3 mod 5): n is "family-uncovered" if every pair has both members exceptional.
// Usage: pairs2 X exc_file
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef long long ll; typedef __int128 LL;
static LL Q(LL x){ return (x*x*x-x)/6; }
static unsigned char*isexc; static ll X;
static int cmpll(const void*a,const void*b){ ll x=*(ll*)a,y=*(ll*)b; return x<y?-1:x>y; }
static int represented(ll m){
  if(m<=X) return !isexc[m] ? 2 : 0;   // 2 = represented per eligible-exception table (m eligible) -- callers only pass eligible m
  for(ll x=0;83*x*x<=m;x++) for(ll y=0;83*x*x+91*y*y<=m;y++){ ll r=m-83*x*x-91*y*y; if(r%99) continue; ll q=r/99; ll z=(ll)sqrtl((long double)q); while(z*z>q)z--; while((z+1)*(z+1)<=q)z++; if(z*z==q) return 1; }
  return 0; }
static ll Ts[200]; static int nT=0;
static LL dlt(ll a,ll T,int j){ return 5*(LL)j-540*(LL)a*a*j-2700*(LL)a*T*j*j-4500*(LL)T*T*j*j*j; }
int main(int argc,char**argv){
  X=atoll(argv[1]); isexc=calloc(X+1,1);
  FILE*f=fopen(argv[2],"r"); ll e; int r4,r5; ll ne=0; ll*E=malloc(sizeof(ll)*400000);
  while(fscanf(f,"%lld %d %d",&e,&r4,&r5)==3){ isexc[e]=1; E[ne++]=e; }
  for(ll p2=1;p2<=8192;p2*=2) for(ll p3=1;p2*p3<=8192;p3*=3) Ts[nT++]=p2*p3;
  ll cap=50000000, nn=0; ll*N=malloc(sizeof(ll)*cap);
  ll pairs=0,both=0,beyond=0,beyond_rep=0; ll maxe_both=0;
  for(ll i=0;i<ne;i++){ e=E[i];
    for(int t=0;t<nT;t++){ ll T=Ts[t]; if(!(781*T*T<e && e<571787*T*T)) continue; LL C=(LL)765219*T*T*T-91*T;
      for(ll a=0;a<5*T;a++) for(int j=0;j<4;j++){
        LL m0=(LL)e-dlt(a,T,j); if(m0%5!=2 && m0%5!=3) continue;
        LL n=C+Q(6*(LL)a)+(LL)T*m0; if(n<(LL)1054000*T*T*T || n>(LL)1336000*T*T*T) continue;
        int j2=(int)(((2-m0)%4+4)%4), j3=(int)(((3-m0)%4+4)%4); if(j!=j2 && j!=j3) continue;
        int k=(j==j2)?j3:j2; LL p=m0+dlt(a,T,k); pairs++;
        if(p<=X){ if(isexc[p]){ both++; if(e>maxe_both) maxe_both=e; if(nn<cap) N[nn++]=(ll)n; } }
        else { beyond++; if(represented((ll)p)) beyond_rep++; }
      } } }
  printf("phase 1: valid pair data containing an eligible exception <= %lld: %lld; doubly exceptional: %lld (largest exception involved: %lld); partners > X: %lld, represented: %lld\n",X,pairs,both,maxe_both,beyond,beyond_rep);
  qsort(N,nn,sizeof(ll),cmpll); ll nd=0; for(ll i=0;i<nn;i++) if(!i||N[i]!=N[i-1]) N[nd++]=N[i];
  ll uncovered=0, maxunc=-1, maxn=N[nd-1];
  for(ll i=0;i<nd;i++){ ll n=N[i]; int anyok=0, npairs=0;
    for(int t=0;t<nT && !anyok;t++){ ll T=Ts[t]; if(!((LL)1054000*T*T*T<=n && n<=(LL)1336000*T*T*T)) continue; LL C=(LL)765219*T*T*T-91*T;
      ll a0=-1; for(ll s=0;s<T;s++) if(((LL)n-C-Q(6*(LL)s))%T==0){ a0=s; break; }
      if(a0<0) continue;
      for(int kk=0;kk<5 && !anyok;kk++){ ll a=a0+kk*T; LL m0=((LL)n-C-Q(6*(LL)a))/T; if(m0%5!=2&&m0%5!=3) continue;
        int j2=(int)(((2-m0)%4+4)%4), j3=(int)(((3-m0)%4+4)%4); npairs++;
        LL p2=m0+dlt(a,T,j2), p3=m0+dlt(a,T,j3);
        if(represented((ll)p2)||represented((ll)p3)) anyok=1; } }
    if(!anyok){ uncovered++; if(n>maxunc) maxunc=n; } }
  printf("phase 2: %lld distinct n with a doubly exceptional pair (largest %lld); n with EVERY valid pair doubly exceptional: %lld (largest %lld)\n",nd,maxn,uncovered,maxunc);
  return 0; }
