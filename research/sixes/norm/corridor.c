// Corridor analysis at the room scale of Lean's dyadic_candidate (h = 2^e, e >= 5 maximal with 2h^3 - h <= n).
// Candidates: a >= 0, b = 2u + 2kh (u the dyadic lift), M = (n - 4Q(h) - Q(a) - Q(b))/h.
// Usage: corridor stats n1 n2 step [lambda]   -> per n: N = #(a,b) with 0 < M <= lambda h^2 (lambda default 1), distinct M,
//            #(M == 1 mod 4), #(sum of two squares), #(sufficient: M == 1 mod 4, no p == 3 mod 4 with p <= sqrt M dividing M)
//        corridor dist n d1 d2 ...  -> distribution of candidate M (0 < M <= h^2) mod each d: N, min/max class count, N/d
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
typedef long long ll; typedef __int128 LL;
static ll Q(ll x){ return (ll)(((LL)x*x*x-x)/6); }
static ll lift(ll R,int e){ ll u=0; for(int i=0;i<e;i++){ ll m=1LL<<(i+1); LL v=(LL)Q(2*u)-R; v%=m; if(v<0) v+=m; if(v) u+=1LL<<i; } return u; }
static int roome(ll n){ int best=-1; for(int e=5;e<21;e++){ ll h=1LL<<e; if(2*h*h*h-h<=n) best=e; } return best; }
static int sos(ll M){ // sum of two squares
  if(M==0) return 1; while(M%2==0) M/=2;
  for(ll p=3;p*p<=M;p+=2){ if(M%p==0){ int c=0; while(M%p==0){M/=p;c++;} if(p%4==3 && (c&1)) return 0; } }
  return M%4!=3; }
static int inbox(ll M,ll h){ for(ll s=0;2*s*s<=M;s++){ ll r=M-s*s; if(r>h*h) continue; ll t=(ll)sqrtl((long double)r); while(t*t>r)t--; while((t+1)*(t+1)<=r)t++; if(t*t==r) return 1; } return 0; }
static int suff(ll M){ if(M%4!=1) return 0; for(ll p=3;p*p<=M;p+=4) if(M%p==0) return 0; return 1; }
// enumerate candidates; returns count, fills arr
static ll cands(ll n,int e,double lam,ll*arr,ll cap){
  ll h=1LL<<e, base=n-4*Q(h), Mx=(ll)(lam*h*h), c=0;
  for(ll a=0;Q(a)<=base;a++){ ll R=base-Q(a); ll u=lift(((R%h)+h)%h,e), b=2*u;
    ll need=R-h*Mx; if(need>0){ ll bm=(ll)cbrtl(6.0L*need)-2; if(bm>b){ ll k=(bm-b)/(2*h); b+=k*2*h; } }
    for(;Q(b)<=R;b+=2*h){ ll rem=R-Q(b); ll M=rem/h; if(M<=0||M>Mx) continue; if(c<cap) arr[c]=M; c++; } }
  return c; }
static int cmpl(const void*a,const void*b){ ll x=*(ll*)a,y=*(ll*)b; return x<y?-1:x>y; }
int main(int argc,char**argv){
  static ll arr[50000000];
  if(!strcmp(argv[1],"stats")){ ll n1=atoll(argv[2]),n2=atoll(argv[3]),st=atoll(argv[4]); double lam=argc>5?atof(argv[5]):1.0;
    for(ll n=n1;n<=n2;n+=st){ int e=roome(n); ll h=1LL<<e; ll c=cands(n,e,lam,arr,50000000); qsort(arr,c,sizeof(ll),cmpl);
      ll dist=0,m1=0,s=0,su=0,ib=0,big=0,bigsos=0; for(ll i=0;i<c;i++){ if(i&&arr[i]==arr[i-1]) continue; dist++; if(arr[i]%4==1) m1++; s+=sos(arr[i]); su+=suff(arr[i]); if(arr[i]>h*h){ big++; if(sos(arr[i])){ bigsos++; ib+=inbox(arr[i],h);} } }
      printf("n=%lld h=2^%d nu=%.3f lam=%.2f N=%lld distinct=%lld distinct/(sqrt(lam)h)=%.3f mod4=1:%lld sos:%lld sufficient:%lld | M>h^2: %lld, sos %lld, sos-in-box %lld\n",n,e,(double)n/((double)h*h*h),lam,c,dist,(double)dist/(sqrt(lam)*h),m1,s,su,big,bigsos,ib); }
  } else if(!strcmp(argv[1],"dist")){ ll n=atoll(argv[2]); int e=roome(n); ll c=cands(n,e,1.0,arr,50000000);
    printf("n=%lld h=2^%d N=%lld\n",n,e,c);
    for(int i=3;i<argc;i++){ ll d=atoll(argv[i]); ll*cnt=calloc(d,sizeof(ll)); for(ll k=0;k<c;k++) cnt[arr[k]%d]++;
      ll mn=cnt[0],mx=cnt[0],zero=0; for(ll r=0;r<d;r++){ if(cnt[r]<mn) mn=cnt[r]; if(cnt[r]>mx) mx=cnt[r]; if(!cnt[r]) zero++; }
      printf("  d=%lld N/d=%.2f min=%lld max=%lld empty_classes=%lld  (max-N/d)/sqrt(N/d)=%.2f\n",d,(double)c/d,mn,mx,zero,(mx-(double)c/d)/sqrt((double)c/d)); free(cnt); }
  }
  return 0;
}
