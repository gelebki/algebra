// Pair/singleton parametrization of the five-window band construction.
// Indices: singleton x = h+u; three pairs with sums D_k = 2h + a_k and differences d_k (d_k == D_k mod 2),
// pair indices h + (a_k +- d_k)/2, window |offset| <= r = ceil(2 sqrt h)  <=>  |u| <= r, |a_k|+|d_k| <= 2r.
// Quartet = pairs 1,2: a_1 + a_2 = q.  Triple = pair 3 + singleton: a_3 + u = j - q.
// Identity: 24(n - Q(x)) - sum (D^3 - 4D) = 3 sum D_k d_k^2.
// Usage: tern H qlist [target]   (qlist like "0,-1" or "all"); windows W5 = (H-1,0),(H,0),(H+1,0),(H,1),(H,-1).
// Output: misses; total choices; min reps / min distinct choices per target; best single-choice coverage; for each target the number of (h,j,q,a1,u) choices that represent it; rho = min over working
// choices of max(|a1 - a2|/2 rounded up, |u|) (distance from the symmetric choice); witness for 'target' if given.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
typedef long long ll;
static ll Q(ll x){ return (x*x*x-x)/6; }
int main(int argc,char**argv){
  ll H=atoll(argv[1]); ll lo=7*Q(H+1), hi=7*Q(H+2)-1, W=hi-lo+1;
  int all=!strcmp(argv[2],"all"); int qs[64],nq=0;
  if(!all){ char buf[256]; strncpy(buf,argv[2],255); buf[255]=0; for(char*t=strtok(buf,",");t;t=strtok(NULL,",")) qs[nq++]=atoi(t); }
  ll tgt=argc>3?atoll(argv[3]):-1;
  int *cnt=calloc(W,sizeof(int)); int *nch=calloc(W,sizeof(int)); int *stamp=malloc(W*sizeof(int)); for(ll i=0;i<W;i++) stamp[i]=-1; int cid=0; ll maxcov=0; int bestch[4]={0}; int *rho=malloc(W*sizeof(int)); for(ll i=0;i<W;i++) rho[i]=1<<30;
  ll hs[5]={H-1,H,H+1,H,H}; int js[5]={0,0,0,1,-1};
  for(int w=0;w<5;w++){
    ll h=hs[w]; int j=js[w]; int r=(int)ceil(2*sqrt((double)h));
    int qlo=all?-4*r:0, qhi=all?4*r:nq-1;
    for(int qi=qlo;qi<=qhi;qi++){ int q=all?qi:qs[qi];
      for(int a1=-2*r;a1<=2*r;a1++){ int a2=q-a1; if(a2<-2*r||a2>2*r) continue;
        for(int u=-r;u<=r;u++){ int a3=j-q-u; if(a3<-2*r||a3>2*r) continue;
          int a[3]={a1,a2,a3}; ll D[3]; for(int k=0;k<3;k++) D[k]=2*h+a[k];
          ll base=24*Q(h+u); for(int k=0;k<3;k++) base+=D[k]*D[k]*D[k]-4*D[k];
          int m[3]; for(int k=0;k<3;k++) m[k]=2*r-abs(a[k]);
          cid++; ll cov=0;
          int rr=abs(a1-a2); rr=(rr+1)/2; if(abs(u)>rr) rr=abs(u);
          for(int d1=(int)(D[0]&1);d1<=m[0];d1+=2) for(int d2=(int)(D[1]&1);d2<=m[1];d2+=2) for(int d3=(int)(D[2]&1);d3<=m[2];d3+=2){
            ll v=base+3*(D[0]*d1*d1+D[1]*(ll)d2*d2+D[2]*(ll)d3*d3); // = 24 n
            ll n=v/24; if(n<lo||n>hi) continue; ll t=n-lo;
            cnt[t]++; if(stamp[t]!=cid){ stamp[t]=cid; nch[t]++; cov++; }
            if(rr<rho[t]) rho[t]=rr;
            if(t==tgt) printf("witness h=%lld j=%d q=%d u=%d | D=(%lld,%lld,%lld) d=(%d,%d,%d) | indices x=%lld pairs (%lld,%lld) (%lld,%lld) (%lld,%lld)\n",
              h,j,q,u,D[0],D[1],D[2],d1,d2,d3,h+u,(D[0]+d1)/2,(D[0]-d1)/2,(D[1]+d2)/2,(D[1]-d2)/2,(D[2]+d3)/2,(D[2]-d3)/2);
          }
          if(cov>maxcov){ maxcov=cov; bestch[0]=w; bestch[1]=q; bestch[2]=a1; bestch[3]=u; }
        }
      }
    }
  }
  ll miss=0,mn=1LL<<60,sum=0,mnc=1LL<<60; int maxrho=0; ll argr=-1;
  for(ll t=0;t<W;t++){ if(!cnt[t]) miss++; else { if(rho[t]>maxrho){maxrho=rho[t];argr=t;} }
    if(cnt[t]<mn) mn=cnt[t]; if(nch[t]<mnc) mnc=nch[t]; sum+=cnt[t]; }
  int r=(int)ceil(2*sqrt((double)H));
  printf("H=%lld r=%d L=%lld misses=%lld choices=%d min_reps=%lld mean_reps=%.1f min_distinct_choices=%lld max_rho=%d (target %lld)\n",H,r,W,miss,cid,mn,(double)sum/W,mnc,maxrho,argr);
  printf("  best single choice covers %lld = %.4f of band (h=%lld j=%d q=%d a1=%d u=%d); bound (r+1)^3/L = %.4f\n",maxcov,(double)maxcov/W,hs[bestch[0]],js[bestch[0]],bestch[1],bestch[2],bestch[3],pow(r+1,3)/(double)W);
  return 0;
}
