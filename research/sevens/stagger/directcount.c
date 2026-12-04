// Fixed n, r: family over ordered (u,v,w)>=0 with M = n - 4Q(r) - Q(u)-Q(v)-Q(w) in (0, r^3], r | M, K = M/r.
// Outputs: X (family size), S = sum r2(K) (exact # of 7-term reps of this shape with this r), fraction K = 1 mod 4,
// and for K = 1 mod 4:  ctrl = sum_K 2*sum_{d|K, d<=K^{1/4}} chi(d),  mid = sum_K 2*sum_{K^{1/4}<d<K^{1/2}} chi(d),
// midabs = same with |chi|, sq = sum_K [K square] chi(sqrt K).   (sum_{d|K} chi(d) = ctrl+mid+sq per K.)
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef long long ll;
static ll Qf(ll t){return (t*t*t-t)/6;}
int main(int argc,char**argv){ ll n=atoll(argv[1]), r=atoll(argv[2]);
  ll KM=r*r; int *cnt=calloc(KM+1,sizeof(int));
  ll N=n-4*Qf(r); ll X=0;
  ll umax=0; while(Qf(umax+1)<=N) umax++;
  for(ll u=0;u<=umax;u++){ ll a=N-Qf(u); if(a<0)break;
    for(ll v=0;v<=umax;v++){ ll b=a-Qf(v); if(b<0)break;
      // w: 0 < b - Q(w) <= r^3
      ll lo=0; // smallest w with b-Q(w) <= r^3
      if(b>r*r*r){ ll w=(ll)cbrt(6.0*(b-r*r*r)); if(w<0)w=0; while(w>0&&b-Qf(w-1)<=r*r*r)w--; while(b-Qf(w)>r*r*r)w++; lo=w;}
      for(ll w=lo;;w++){ ll M=b-Qf(w); if(M<=0)break; if(M%r==0){ cnt[M/r]++; X++; } } } }
  // r2 via chi-divisor sums
  double S=0,ctrl=0,mid=0,midabs=0,sq=0; ll X1=0;
  for(ll K=1;K<=KM;K++){ if(!cnt[K])continue;
    ll s=0; for(ll d=1;d*d<=K;d++) if(K%d==0){ int cd=(d%2==0)?0:((d%4==1)?1:-1); int ce=((K/d)%2==0)?0:(((K/d)%4==1)?1:-1); s+=cd; if(d*d!=K) s+=ce; }
    S+=4.0*s*cnt[K];
    if(K%4==1){ X1+=cnt[K]; double K4=pow((double)K,0.25);
      for(ll d=1;d*d<=K;d++) if(K%d==0){ int cd=(d%4==1)?1:-1;
        if(d*d==K) sq+=cd*cnt[K]; else if(d<=K4) ctrl+=2.0*cd*cnt[K]; else {mid+=2.0*cd*cnt[K]; midabs+=2.0*cnt[K];} } } }
  printf("n=%lld r=%lld X=%lld S=sum r2=%.0f (S/X=%.3f)  frac(K=1 mod 4)=%.3f  | K=1(4): ctrl=%.0f mid=%.0f |mid|max=%.0f sq=%.0f  ctrl/X1=%.3f mid/X1=%.3f midabs/X1=%.3f\n",
    n,r,X,S,S/X,(double)X1/X,ctrl,mid,midabs,sq,ctrl/X1,mid/X1,midabs/X1);
}
