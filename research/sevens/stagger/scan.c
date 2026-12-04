// For every n in [n0,n1]: family P(n) = all primes r>=5 whose elementary window (auto d) contains n,
// w in [0,r), z in [0,(r-1)/2] solving the congruence. Report n with 0 successes and min successes per decade.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef long long ll;
static ll Qf(ll w){return (w*w*w-w)/6;}
#define RMAX 3000
int isp[RMAX+1]; ll *sqt[RMAX+1]; ll *qmod[RMAX+1]; char *S2; ll S2max;
int main(int argc,char**argv){
  ll n0=atoll(argv[1]),n1=atoll(argv[2]);
  for(int i=2;i<=RMAX;i++)isp[i]=1; for(int i=2;i*i<=RMAX;i++)if(isp[i])for(int j=i*i;j<=RMAX;j+=i)isp[j]=0;
  S2max=(ll)RMAX*RMAX; S2=calloc(S2max+1,1); for(ll x=0;x*x<=S2max;x++)for(ll y=x;x*x+y*y<=S2max;y++)S2[x*x+y*y]=1;
  for(int r=5;r<=RMAX;r++) if(isp[r]){ sqt[r]=malloc(r*sizeof(ll)); for(int a=0;a<r;a++)sqt[r][a]=-1; for(ll z=0;z<=(r-1)/2;z++)sqt[r][z*z%r]=z;
     qmod[r]=malloc(r*sizeof(ll)); for(ll w=0;w<r;w++)qmod[r][w]=Qf(w)%r; }
  ll zeros=0, lastzero=-1; int minS=1<<30; ll argmin=-1;
  for(ll n=n0;n<=n1;n++){
    int S=0, fam=0;
    ll rlo=(ll)cbrt(n/2.2), rhi=(ll)cbrt(n/1.3)+2;
    for(ll r=rlo>5?rlo:5;r<=rhi&&r<=RMAX;r++){ if(!isp[r])continue;
      ll d=(r%4==1)?1:-1;
      ll A=r*r*(r+d)+Qf(r-1)+(r+d)*((r-1)/2)*((r-1)/2), B=r*r*(r+d)+r*r*r;
      if(n<A||n>B) continue; fam++;
      ll N=n-r*r*(r+d); ll c=N%r;
      for(ll w=0;w<r;w++){ ll a=((c-qmod[r][w])%r+r)%r; if(d==-1)a=(r-a)%r; ll z=sqt[r][a]; if(z<0)continue;
        ll K=(N-Qf(w)-(r+d)*z*z)/r; if(S2[K]){S++; break;} } // existence only per r
      if(S) break;
    }
    if(!S){zeros++; lastzero=n; if(zeros<=30||n>n1-1000) printf("FAIL n=%lld (family size %d primes)\n",n,fam);}
  }
  printf("range [%lld,%lld]: #fail=%lld last fail=%lld\n",n0,n1,zeros,lastzero);
}
