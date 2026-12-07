// Dyadic equal-centre six-term family:
//   n = Q(h-s)+Q(h+s)+Q(h-t)+Q(h+t)+Q(a)+Q(b) = 4Q(h) + h(s^2+t^2) + Q(a) + Q(b),
//   h = 2^e >= 1, a,b >= 0, 0 <= s,t <= h.  Family F0: b even.  (ODD=1: b of either parity, see below.)
// For h = 2^e, u -> Q(2u) = (4u^3-u)/3 permutes Z/h, so for each a the even b with h | n-4Q(h)-Q(a)-Q(b)
// are exactly b = 2u + 2kh (u the lifted root, k >= 0).  Every such b with 0 <= M <= 2h^2 is tried.
// Modes:
//   dy band H          targets [6Q(H+1), 6Q(H+2)-1]  (six-term band)
//   dy range lo hi     targets lo..hi
//   dy list            targets from stdin (one per line; lines starting with '#' skipped)
//   dy diag n          per scale h: #(a,b) candidates, distinct quotients M>=0, <=2h^2, sum of two squares, in box
//   dy brute lo hi     exhaustive a,b reference (all even b, all dyadic h); compares with the lifting search
// Env: MODE=room (only the scale of Lean's dyadic_candidate: max e>=5 with 2h^3-h <= n) | MODE=top (largest h with 4Q(h) <= n);
//      SCALES=all (default: all dyadic h with 4Q(h) <= n) or SCALES=e1,e2,... ; WIT=1 prints a witness per target;
//      ODD=1 also allows odd b (Q(2u+1) mod h is NOT a permutation; odd b are enumerated by residue class).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
typedef long long ll; typedef __int128 LL;
static ll Q(ll x){ return (ll)(((LL)x*x*x-x)/6); }
static int nsc=0, sc[64], wit=0, odd=0;
static unsigned char *box[32]; // box[e][M>>3] bit: M = s^2+t^2 with 0<=s,t<=2^e
static unsigned char *getbox(int e){
  if(box[e]) return box[e]; ll h=1LL<<e, Mx=2*h*h; unsigned char*b=calloc(Mx/8+1,1);
  for(ll s=0;s<=h;s++) for(ll t=s;t<=h;t++){ ll M=s*s+t*t; b[M>>3]|=1<<(M&7); }
  return box[e]=b;
}
static int inbox(int e, ll M, ll*S, ll*T){
  ll h=1LL<<e; if(M<0||M>2*h*h) return 0;
  if(e<=13){ unsigned char*b=getbox(e); if(!((b[M>>3]>>(M&7))&1)) return 0; if(!S) return 1; }
  for(ll s=0; 2*s*s<=M; s++){ ll r=M-s*s; if(r>h*h) continue; ll t=(ll)sqrtl((long double)r); while(t*t>r) t--; while((t+1)*(t+1)<=r) t++;
    if(t*t==r){ if(S){*S=s;*T=t;} return 1; } }
  return 0;
}
static ll lift(ll R, int e){ // u in [0,2^e) with Q(2u) == R mod 2^e
  ll u=0; for(int i=0;i<e;i++){ ll m=1LL<<(i+1); LL v=(LL)Q(2*u)-R; v%=m; if(v<0) v+=m; if(v) u+=1LL<<i; } return u;
}
static int mode=0; // 0 all admissible, 1 room scale only (as in Lean dyadic_candidate), 2 top admissible scale only
static int scales(ll n,int*es){ int k=0;
  if(mode==1){ int best=-1; for(int e=5;e<40;e++){ ll h=1LL<<e; if((double)h*h*h>4e18) break; if(2*h*h*h-h<=n) best=e; } if(best>=0) es[k++]=best; return k; }
  if(mode==2){ int best=-1; for(int e=0;e<40;e++){ ll h=1LL<<e; if((double)h*h*h>4e18) break; if(4*Q(h)<=n) best=e; } if(best>=0) es[k++]=best; return k; } if(nsc){ for(int i=0;i<nsc;i++) if(4*Q(1LL<<sc[i])<=n) es[k++]=sc[i]; return k; }
  for(int e=0;e<40;e++){ ll h=1LL<<e; if((double)h*h*h>4e18) break; if(4*Q(h)<=n) es[k++]=e; } return k; }
// try one scale; return 1 on success
static int try_scale(ll n,int e,ll*wa,ll*wb,ll*ws,ll*wt){
  ll h=1LL<<e, base=n-4*Q(h); if(base<0) return 0; ll Mx=2*h*h;
  for(ll a=0; Q(a)<=base; a++){
    ll R=base-Q(a);
    if(!odd){
      ll u=lift(((R%h)+h)%h,e), b=2*u;
      // skip b with M > 2h^2: need Q(b) >= R - h*Mx
      ll need=R-h*Mx; if(need>0){ ll bm=(ll)cbrtl(6.0L*need)-2; if(bm>b){ ll k=(bm-b)/(2*h); b+=k*2*h; } }
      for(; Q(b)<=R; b+=2*h){ ll rem=R-Q(b); if(rem%h) { fprintf(stderr,"lift error n=%lld e=%d a=%lld b=%lld\n",n,e,a,b); exit(1);} ll M=rem/h; if(M>Mx) continue;
        if(inbox(e,M,NULL,NULL)){ if(wa){*wa=a;*wb=b;inbox(e,M,ws,wt);} return 1; } }
    } else {
      for(ll b=0; Q(b)<=R; b++){ ll rem=R-Q(b); if(rem%h) continue; ll M=rem/h; if(M>Mx) continue;
        if(inbox(e,M,NULL,NULL)){ if(wa){*wa=a;*wb=b;inbox(e,M,ws,wt);} return 1; } }
    }
  }
  return 0;
}
static int solve(ll n,int*he,ll*wa,ll*wb,ll*ws,ll*wt){ int es[64]; int k=scales(n,es);
  for(int i=k-1;i>=0;i--) if(try_scale(n,es[i],wa,wb,ws,wt)){ if(he)*he=es[i]; return 1; } return 0; }
static void report(ll n){ int e; ll a,b,s,t;
  if(solve(n,&e,&a,&b,&s,&t)){ if(wit){ ll h=1LL<<e; ll chk=4*Q(h)+h*(s*s+t*t)+Q(a)+Q(b);
      printf("%lld ok h=%lld a=%lld b=%lld s=%lld t=%lld indices (%lld,%lld,%lld,%lld,%lld,%lld)%s\n",n,h,a,b,s,t,h-s,h+s,h-t,h+t,a,b,chk==n?"":" CHECKFAIL"); } }
  else printf("%lld MISS\n",n); }
int main(int argc,char**argv){
  const char*S=getenv("SCALES"); if(S&&strcmp(S,"all")){ char buf[256]; strncpy(buf,S,255); for(char*t=strtok(buf,",");t;t=strtok(NULL,",")) sc[nsc++]=atoi(t); }
  wit=getenv("WIT")!=NULL; { const char*m=getenv("MODE"); if(m&&!strcmp(m,"room")) mode=1; if(m&&!strcmp(m,"top")) mode=2; } odd=getenv("ODD")!=NULL;
  if(!strcmp(argv[1],"band")||!strcmp(argv[1],"range")){
    ll lo,hi; if(argv[1][0]=='b'){ ll H=atoll(argv[2]); lo=6*Q(H+1); hi=6*Q(H+2)-1; } else { lo=atoll(argv[2]); hi=atoll(argv[3]); }
    ll miss=0; for(ll n=lo;n<=hi;n++){ int e; ll a,b,s,t; if(!solve(n,&e,&a,&b,&s,&t)){ miss++; printf("MISS %lld\n",n); } else if(wit) report(n); }
    printf("targets %lld..%lld misses %lld\n",lo,hi,miss);
  } else if(!strcmp(argv[1],"list")){ char line[256]; ll c=0,m=0;
    while(fgets(line,256,stdin)){ if(line[0]=='#') continue; ll n=atoll(line); c++; int e; ll a,b,s,t;
      if(solve(n,&e,&a,&b,&s,&t)){ if(wit) report(n); } else { m++; printf("%lld MISS\n",n); } }
    printf("list: %lld targets, %lld misses\n",c,m);
  } else if(!strcmp(argv[1],"diag")){ ll n=atoll(argv[2]); int es[64]; int k=scales(n,es);
    for(int i=0;i<k;i++){ int e=es[i]; ll h=1LL<<e, base=n-4*Q(h), Mx=2*h*h; ll cand=0,nonneg=0,le=0,sos=0,inb=0;
      ll cap=Mx+1; unsigned char*seen=calloc(cap/8+1,1);
      for(ll a=0;Q(a)<=base;a++){ ll R=base-Q(a); ll u=lift(((R%h)+h)%h,e);
        for(ll b=2*u;Q(b)<=R;b+=2*h){ cand++; ll M=(R-Q(b))/h; nonneg++; if(M>Mx) continue; if((seen[M>>3]>>(M&7))&1) continue; seen[M>>3]|=1<<(M&7); le++;
          // sum of two squares (unrestricted)
          int ok=0; for(ll s=0;2*s*s<=M;s++){ ll r=M-s*s; ll t=(ll)sqrtl((long double)r); while(t*t>r)t--; while((t+1)*(t+1)<=r)t++; if(t*t==r){ok=1;break;} }
          sos+=ok; inb+=inbox(e,M,NULL,NULL); } }
      free(seen);
      printf("n=%lld h=2^%d n/h^3=%.4f candidates=%lld distinct M in [0,2h^2]=%lld sum2sq=%lld inbox=%lld\n",n,e,(double)n/((double)h*h*h),cand,le,sos,inb); (void)nonneg; }
  } else if(!strcmp(argv[1],"brute")){ ll lo=atoll(argv[2]),hi=atoll(argv[3]),bad=0,miss=0;
    for(ll n=lo;n<=hi;n++){ int es[64]; int k=scales(n,es); int ref=0;
      for(int i=0;i<k&&!ref;i++){ int e=es[i]; ll h=1LL<<e, base=n-4*Q(h);
        for(ll a=0;Q(a)<=base&&!ref;a++) for(ll b=0;Q(a)+Q(b)<=base&&!ref;b+=(odd?1:2)){ ll rem=base-Q(a)-Q(b); if(rem%h) continue; if(inbox(e,rem/h,NULL,NULL)) ref=1; } }
      int fast=solve(n,NULL,NULL,NULL,NULL,NULL); if(fast!=ref){ bad++; printf("MISMATCH n=%lld ref=%d fast=%d\n",n,ref,fast); } if(!ref) miss++; }
    printf("brute %lld..%lld: %lld mismatches, %lld misses\n",lo,hi,bad,miss);
  }
  return 0;
}
