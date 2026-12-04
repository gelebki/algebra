// For prime r: c* = residue minimizing #candidates (w in [0,r) with delta*(c-Q(w)) a square or 0 mod r).
// Then sample n in the elementary window with N = c* mod r; report #cand, #distinct K, #K sum of two squares.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef long long ll; typedef __int128 i128;
static ll Qf(ll w){return (w*w*w-w)/6;}
static int s2(ll K){ if(K==0)return 1; while(K%2==0)K/=2; for(ll p=3;p*p<=K;p+=2){int e=0;while(K%p==0){K/=p;e++;} if((p%4==3)&&(e&1))return 0;} return !(K%4==3);}
int cmp(const void*a,const void*b){ll x=*(ll*)a,y=*(ll*)b;return x<y?-1:x>y;}
int main(int argc,char**argv){ ll r=atoll(argv[1]); int samples=atoi(argv[2]); ll d=(r%4==1)?1:-1;
  char*isq=calloc(r,1); ll*sq=malloc(r*sizeof(ll)); for(ll a=0;a<r;a++)sq[a]=-1; for(ll z=(r-1)/2;z>=0;z--){sq[z*z%r]=z;isq[z*z%r]=1;}
  ll*qm=malloc(r*sizeof(ll)); for(ll w=0;w<r;w++)qm[w]=(ll)(((i128)w*w*w-w)/6 % r);
  // #cand(c) for all c: O(r^2) -> fine up to 1e4; for larger r sample c
  ll best=-1,bc=1<<30, worstc=0; ll tries = r<=20000? r : 20000;
  for(ll t=0;t<tries;t++){ ll c = r<=20000? t : (ll)((double)rand()/RAND_MAX*(r-1)); ll cnt=0;
    for(ll w=0;w<r;w++){ll a=((c-qm[w])%r+r)%r; if(d==-1)a=(r-a)%r; if(isq[a])cnt++;}
    if(cnt<bc){bc=cnt;best=c;} }
  ll A=r*r*(r+d)+Qf(r-1)+(r+d)*((r-1)/2)*((r-1)/2), B=r*r*(r+d)+r*r*r;
  printf("r=%lld d=%+lld  worst residue c=%lld  #cand=%lld  (r-2sqrt r)/2=%.0f\n",r,d,best,bc,(r-2*sqrt(r))/2);
  ll*Ks=malloc(r*sizeof(ll));
  for(int s=0;s<samples;s++){ ll n0=A+(ll)((double)rand()/RAND_MAX*(B-A-r)); ll N=n0-r*r*(r+d); ll shift=((best-N)%r+r)%r; ll n=n0+shift; N=n-r*r*(r+d);
    int C=0; for(ll w=0;w<r;w++){ll a=((N%r-qm[w])%r+r)%r; if(d==-1)a=(r-a)%r; ll z=sq[a]; if(z<0)continue; Ks[C++]=(N-Qf(w)-(r+d)*z*z)/r;}
    qsort(Ks,C,sizeof(ll),cmp); int D=0,S=0; for(int i=0;i<C;i++){ if(i&&Ks[i]==Ks[i-1])continue; D++; if(s2(Ks[i]))S++; }
    printf("   n=%lld N/r^3=%.3f  #cand=%d  #distinct=%d  #success=%d  success/distinct=%.3f\n",n,(double)N/r/r/r,C,D,S,(double)S/D); }
}
