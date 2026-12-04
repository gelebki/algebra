// Single-prime family E(r): r prime, n in [A(r),B(r)], w in [0,r), z in [0,(r-1)/2] the unique sqrt of N-Q(w) mod r.
// Here N = n - r^2(r+1). Every such (w,z) gives K=(N-Q(w)-(r+1)z^2)/r in [0,r^2], and n = Q(w)+ 2 pairs at r + 1 pair at r+1.
// Report for each r: min over n of #candidates, #distinct K, #successes (K = sum of two squares); #n with 0 successes.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef long long ll;
static int isprime(ll p){if(p<2)return 0;for(ll q=2;q*q<=p;q++)if(p%q==0)return 0;return 1;}
int main(int argc,char**argv){
  int R0=atoi(argv[1]),R1=atoi(argv[2]);
  for(ll r=R0;r<=R1;r++){ if(!isprime(r)||r<5) continue;
    ll maxK=r*r; char*s2=calloc(maxK+1,1);
    for(ll x=0;x*x<=maxK;x++)for(ll y=x;x*x+y*y<=maxK;y++)s2[x*x+y*y]=1;
    ll*Qw=malloc(r*sizeof(ll)); for(ll w=0;w<r;w++)Qw[w]=(w*w*w-w)/6;
    ll*sq=malloc(r*sizeof(ll)); for(ll a=0;a<r;a++)sq[a]=-1; for(ll z=0;z<=(r-1)/2;z++){ll a=z*z%r; sq[a]=z;}
    ll A=r*r*(r+1)+(( (r-1)*(r-1)*(r-1)-(r-1))/6)+(r+1)*((r-1)/2)*((r-1)/2), B=r*r*(r+1)+r*r*r;
    ll minS=1<<30,argS=-1,zeroS=0,minC=1<<30,minD=1<<30; ll totS=0,cnt=0;
    char*seen=calloc(maxK+1,1); ll*list=malloc(r*sizeof(ll));
    for(ll n=A;n<=B;n++){ ll N=n-r*r*(r+1); ll c=N%r; int C=0,S=0,D=0;
      for(ll w=0;w<r;w++){ ll a=((c-Qw[w])%r+r)%r; ll z=sq[a]; if(z<0)continue; C++;
        ll num=N-Qw[w]-(r+1)*z*z; ll K=num/r; if(num%r){printf("BUG\n");return 1;}
        if(K<0||K>maxK){printf("RANGE BUG\n");return 1;}
        if(!seen[K]){seen[K]=1;list[D++]=K; if(s2[K])S++;} }
      for(int i=0;i<D;i++)seen[list[i]]=0;
      if(S<minS){minS=S;argS=n;} if(S==0)zeroS++; if(C<minC)minC=C; if(D<minD)minD=D; totS+=S;cnt++;}
    printf("r=%lld n-range=[%lld,%lld] (%lld n)  min#cand=%d  min#distinctK=%d  min#success=%lld at n=%lld  #n with 0 success=%lld  mean success=%.1f\n",
       r,A,B,cnt,minC,minD,minS,argS,zeroS,(double)totS/cnt);
    fflush(stdout); free(s2);free(Qw);free(sq);free(seen);free(list);}
}
