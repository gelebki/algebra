// Branch-resolved residue statistics of the quotients M at scale h = 2^e, modulus p (odd prime, default 7).
//   c = n - 4Q(h),  F(x) = Q(2x).
//   even-even branch: a = 2x, b = 2y, F(x)+F(y) == c (mod h); lines sigma = x+y, d = x-y, M = (c - 2Q(sigma) - sigma d^2)/h
//   odd-even  branch: a = 2x+1, b = 2y.
// Only pairs with 0 < M <= h^2 are counted, with multiplicity (ordered pairs (a,b)); distinct M are also reported.
// Laws compared for each branch:
//   CC (curve count, REPORT15):  N * #{(u,w) mod p : Q(u)+Q(w) == c - h r} / p^2
//   LINE (even-even only):       sum over lines sigma of (points on the line) * #{d mod p : (c-2Q(sigma)-sigma d^2)/h == r}/p
// Usage: branch n e [p]
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef long long ll; typedef __int128 LL;
static ll Q(ll x){ return (ll)(((LL)x*x*x-x)/6); }
static ll F(ll x){ return Q(2*x); }
static ll lift(ll R,int e){ ll u=0; for(int i=0;i<e;i++){ ll m=1LL<<(i+1); LL v=(LL)F(u)-R; v%=m; if(v<0) v+=m; if(v) u+=1LL<<i; } return u; }
static ll md(ll a,ll m){ a%=m; return a<0?a+m:a; }
static int cmpl(const void*a,const void*b){ ll x=*(ll*)a,y=*(ll*)b; return x<y?-1:x>y; }
int main(int argc,char**argv){
  ll n=atoll(argv[1]); int e=atoi(argv[2]); int p=argc>3?atoi(argv[3]):7;
  ll h=1LL<<e, c=n-4*Q(h), Mx=h*h; int v=0; { ll t=c; if(t==0) v=99; else while(t%2==0){t/=2;v++;} }
  double *cc=calloc(p,sizeof(double)); { int*pr=calloc(p,sizeof(int)); for(int u=0;u<p;u++)for(int w=0;w<p;w++) pr[md(Q(u)+Q(w),p)]++;
    for(int r=0;r<p;r++) cc[r]=pr[md(c-h*r,p)]/(double)(p*p); free(pr); }
  static ll Mee[20000000], Moe[20000000]; ll nee=0,noe=0;
  ll *obs_ee=calloc(p,sizeof(ll)), *obs_oe=calloc(p,sizeof(ll)); double *line=calloc(p,sizeof(double));
  // even-even: iterate x; y in lifted class
  ll lines=0; ll lastsig=-1;
  // per-line accumulation: store (sigma, M) then group
  typedef struct { ll s; ll M; } pt; pt*P=malloc(sizeof(pt)*20000000); ll np=0;
  for(ll x=0;F(x)<=c;x++){ ll R=c-F(x); ll y=lift(md(R,h),e);
    ll need=R-h*Mx; if(need>0){ ll ym=(ll)cbrtl(6.0L*need/8.0L)-2; if(ym>y) y+=((ym-y)/h)*h; }
    for(;F(y)<=R;y+=h){ ll rem=R-F(y); ll M=rem/h; if(M<=0||M>Mx) continue; Mee[nee++]=M; obs_ee[md(M,p)]++; P[np].s=x+y; P[np].M=M; np++; } }
  // line law: for each sigma present, weight = #points on it
  { qsort(P,np,sizeof(pt),cmpl); ll i=0; while(i<np){ ll s=P[i].s, j=i; while(j<np&&P[j].s==s) j++; lines++;
      int cnt[64]={0}; ll A=c-2*Q(s); // M = (A - s d^2)/h ; h invertible mod p
      ll hinv=1; for(ll t=1;t<p;t++) if(md(h*t,p)==1) hinv=t;
      for(int d=0;d<p;d++){ ll r=md(md(A - md(s,p)*d*d,p)*hinv,p); cnt[r]++; }
      for(int r=0;r<p;r++) line[r]+= (double)(j-i)*cnt[r]/p;
      i=j; } }
  for(ll a=1;Q(a)<=c;a+=2){ ll R=c-Q(a); ll y=lift(md(R,h),e);
    ll need=R-h*Mx; if(need>0){ ll ym=(ll)cbrtl(6.0L*need/8.0L)-2; if(ym>y) y+=((ym-y)/h)*h; }
    for(;F(y)<=R;y+=h){ ll M=(R-F(y))/h; if(M<=0||M>Mx) continue; Moe[noe++]=M; obs_oe[md(M,p)]++; } }
  qsort(Mee,nee,sizeof(ll),cmpl); qsort(Moe,noe,sizeof(ll),cmpl); ll dee=0,doe=0;
  for(ll i=0;i<nee;i++) if(!i||Mee[i]!=Mee[i-1]) dee++; for(ll i=0;i<noe;i++) if(!i||Moe[i]!=Moe[i-1]) doe++;
  double ecc=0,eline=0,eoe=0;
  printf("n=%lld h=2^%d nu=%.3f v2(c)=%d | even-even: pairs=%lld distinct=%lld lines=%lld | odd-even: pairs=%lld distinct=%lld\n",n,e,(double)n/((double)h*h*h),v,nee,dee,lines,noe,doe);
  printf("  r : EE obs  CC  LINE | OE obs  CC\n");
  for(int r=0;r<p;r++){ double a1=nee*cc[r], b1=noe*cc[r];
    printf("  %d : %6lld %8.1f %8.1f | %6lld %8.1f\n",r,obs_ee[r],a1,line[r],obs_oe[r],b1);
    if(fabs(obs_ee[r]-a1)>ecc) ecc=fabs(obs_ee[r]-a1); if(fabs(obs_ee[r]-line[r])>eline) eline=fabs(obs_ee[r]-line[r]); if(fabs(obs_oe[r]-b1)>eoe) eoe=fabs(obs_oe[r]-b1); }
  printf("  max|EE-CC|=%.1f  max|EE-LINE|=%.1f  (lines=%lld, h/2^v=%.1f, 2^v=%.0f)  max|OE-CC|=%.1f  sqrt(N_oe/p)=%.1f\n",ecc,eline,lines,v<60?h/pow(2,v):0.0,v<60?pow(2,v):0.0,eoe,sqrt(noe/(double)p));
  return 0;
}
