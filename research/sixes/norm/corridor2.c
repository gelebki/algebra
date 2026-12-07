// Centres h and c*h (h = 2^e):  n = 2Q(h) + 2Q(ch) + h(s^2 + c t^2) + Q(a) + Q(b),  |s| <= h, |t| <= ch.
// Same modulus h, so the dyadic lift of b is unchanged. Corridor 0 < M <= lam*h^2.
// Usage: corridor2 c e lam n  -> distinct M, z = sqrt(lam) h, #represented by s^2+c t^2 (any size), #in box,
//        for c = 2 also #sufficient (M == 1,3 mod 8, no prime == 5,7 mod 8 up to sqrt M)
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef long long ll; typedef __int128 LL;
static ll Q(ll x){ return (ll)(((LL)x*x*x-x)/6); }
static ll lift(ll R,int e){ ll u=0; for(int i=0;i<e;i++){ ll m=1LL<<(i+1); LL v=(LL)Q(2*u)-R; v%=m; if(v<0) v+=m; if(v) u+=1LL<<i; } return u; }
static int cmpl(const void*a,const void*b){ ll x=*(ll*)a,y=*(ll*)b; return x<y?-1:x>y; }
static int rep(ll M,ll c,ll sb,ll tb){ for(ll t=0;c*t*t<=M && t<=tb;t++){ ll r=M-c*t*t; ll s=(ll)sqrtl((long double)r); while(s*s>r)s--; while((s+1)*(s+1)<=r)s++; if(s*s==r && s<=sb) return 1; } return 0; }
static int suff2(ll M){ if(M%8!=1 && M%8!=3) return 0; for(ll p=5;p*p<=M;p+=2){ if(p%8!=5&&p%8!=7) continue; if(M%p==0) return 0; } return 1; }
int main(int argc,char**argv){
  ll c=atoll(argv[1]); int e=atoi(argv[2]); double lam=atof(argv[3]); ll n=atoll(argv[4]);
  ll h=1LL<<e, base=n-2*Q(h)-2*Q(c*h), Mx=(ll)(lam*h*h); if(base<0){ printf("no room\n"); return 0; }
  static ll arr[20000000]; ll k=0;
  for(ll a=0;Q(a)<=base;a++){ ll R=base-Q(a); ll b=2*lift(((R%h)+h)%h,e);
    ll need=R-h*Mx; if(need>0){ ll bm=(ll)cbrtl(6.0L*need)-2; if(bm>b){ b+=((bm-b)/(2*h))*2*h; } }
    for(;Q(b)<=R;b+=2*h){ ll M=(R-Q(b))/h; if(M>0&&M<=Mx) arr[k++]=M; } }
  qsort(arr,k,sizeof(ll),cmpl); ll d=0,any=0,box=0,su=0;
  for(ll i=0;i<k;i++){ if(i&&arr[i]==arr[i-1]) continue; d++; any+=rep(arr[i],c,1LL<<40,1LL<<40); box+=rep(arr[i],c,h,c*h); if(c==2) su+=suff2(arr[i]); }
  printf("c=%lld h=2^%d nu=%.2f lam=%.1f distinct=%lld distinct/z=%.3f rep=%lld inbox=%lld%s",c,e,(double)n/((double)h*h*h),lam,d,(double)d/(sqrt(lam)*h),any,box,c==2?"":"\n");
  if(c==2) printf(" sufficient=%lld\n",su);
  return 0;
}
