// Single-prime family with third center r+d, d=+1 or -1.  n - Q(w) - d z^2 = r(x^2+y^2+z^2 + r^2 + r d + d^2 - 1)
// K = (N - Q(w) - (r+d) z^2)/r with N = n - r^2(r+d). Elementary box: w in [0,r), z in [0,(r-1)/2].
// mode: d=+1, d=-1, or d=0 meaning "auto": d=+1 if r=1 mod 4 else -1; d=2 meaning "both" (union of the two families).
#include <stdio.h>
#include <stdlib.h>
typedef long long ll;
static int isprime(ll p){if(p<2)return 0;for(ll q=2;q*q<=p;q++)if(p%q==0)return 0;return 1;}
static ll Qf(ll w){return (w*w*w-w)/6;}
int main(int argc,char**argv){
  int R0=atoi(argv[1]),R1=atoi(argv[2]),mode=atoi(argv[3]);
  for(ll r=R0;r<=R1;r++){ if(!isprime(r)||r<5) continue;
    int ds[2],nd=0;
    if(mode==1||mode==-1){ds[0]=mode;nd=1;} else if(mode==0){ds[0]=(r%4==1)?1:-1;nd=1;} else {ds[0]=1;ds[1]=-1;nd=2;}
    ll maxK=r*r; char*s2=calloc(maxK+1,1);
    for(ll x=0;x*x<=maxK;x++)for(ll y=x;x*x+y*y<=maxK;y++)s2[x*x+y*y]=1;
    ll*sq=malloc(r*sizeof(ll)); for(ll a=0;a<r;a++)sq[a]=-1; for(ll z=0;z<=(r-1)/2;z++){ll a=z*z%r; sq[a]=z;}
    // common n-range: intersection of the elementary windows of the chosen d's
    ll A=-1,B=1LL<<62;
    for(int i=0;i<nd;i++){ll d=ds[i]; ll a=r*r*(r+d)+Qf(r-1)+(r+d)*((r-1)/2)*((r-1)/2), b=r*r*(r+d)+r*r*r; if(a>A)A=a; if(b<B)B=b;}
    char*seen=calloc(maxK+1,1); ll*list=malloc(2*r*sizeof(ll));
    ll minS=1<<30,argS=-1,zeroS=0,totS=0,cnt=0;
    for(ll n=A;n<=B;n++){ int S=0,D=0;
      for(int i=0;i<nd;i++){ ll d=ds[i]; ll N=n-r*r*(r+d);
        for(ll w=0;w<r;w++){ ll a=(((N-Qf(w))%r)+r)%r; if(d==-1) a=(r-a)%r; // d=-1: Q(w)-z^2 = N mod r  => z^2 = Q(w)-N
          ll z=sq[a]; if(z<0)continue;
          ll num=N-Qf(w)-(r+d)*z*z; if(num%r){printf("BUG %lld\n",d);return 1;} ll K=num/r;
          if(K<0||K>maxK){printf("RANGE\n");return 1;}
          if(!seen[K]){seen[K]=1;list[D++]=K; if(s2[K])S++;} } }
      for(int i=0;i<D;i++)seen[list[i]]=0;
      if(S<minS){minS=S;argS=n;} if(S==0)zeroS++; totS+=S;cnt++;}
    printf("r=%lld (r%%4=%lld) mode=%d  #n=%lld  min#success=%lld at n=%lld  #n zero=%lld  mean=%.1f\n",r,r%4,mode,cnt,minS,argS,zeroS,(double)totS/cnt);
    fflush(stdout); free(s2);free(sq);free(seen);free(list);}
}
