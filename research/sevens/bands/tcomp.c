// T-completeness check: for each S in [Smin,Smax], is every T in [-w,w] achieved by a 7-tuple of offsets
// |z_i| <= r = ceil(2 sqrt H) with sum z = 0, sum z^2 = 2S, sum z^3 = 6T ?   (w = ceil(H/2))
// Meet in the middle: 3-tuples x 4-tuples. Prints the S values that fail and how many T are missing.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
typedef long long ll;
int main(int argc,char**argv){
  ll H=atoll(argv[1]); int r=(int)ceil(2*sqrt((double)H)); ll w=(H+1)/2;
  ll Smin=(7*(H+1))/2-1, Smax=7*H+14;
  int n=2*r+1;
  // 4-tuples: index by (j4, S4): store list of T4 (as 6*T4 = sum z^3, keep raw cube sums)
  int J4=4*r, S4max=4*r*r;  // sum z^2 <= 4 r^2
  // bucket counts
  ll nb=(ll)(2*J4+1)*(S4max+1);
  ll *cnt=calloc(nb+1,sizeof(ll));
  #define IDX(j,s) ((ll)((j)+J4)*(S4max+1)+(s))
  for(int a=-r;a<=r;a++)for(int b=a;b<=r;b++)for(int c=b;c<=r;c++)for(int d=c;d<=r;d++){
    cnt[IDX(a+b+c+d,a*a+b*b+c*c+d*d)+1]++; }
  for(ll i=0;i<nb;i++) cnt[i+1]+=cnt[i];
  ll tot=cnt[nb]; ll *cub=malloc(sizeof(ll)*tot); ll *pos=malloc(sizeof(ll)*(nb+1)); memcpy(pos,cnt,sizeof(ll)*(nb+1));
  for(int a=-r;a<=r;a++)for(int b=a;b<=r;b++)for(int c=b;c<=r;c++)for(int d=c;d<=r;d++){
    ll k=IDX(a+b+c+d,a*a+b*b+c*c+d*d); cub[pos[k]++]=(ll)a*a*a+(ll)b*b*b+(ll)c*c*c+(ll)d*d*d; }
  ll nS=Smax-Smin+1, W=2*w+1;
  unsigned char *hit=calloc(nS*W,1);
  for(int a=-r;a<=r;a++)for(int b=a;b<=r;b++)for(int c=b;c<=r;c++){
    int j3=a+b+c, s3=a*a+b*b+c*c; ll c3=(ll)a*a*a+(ll)b*b*b+(ll)c*c*c;
    int j4=-j3; if(j4<-J4||j4>J4) continue;
    for(ll S=Smin;S<=Smax;S++){
      ll s4=2*S-s3; if(s4<0||s4>S4max) continue;
      ll k=IDX(j4,s4);
      for(ll p=cnt[k];p<cnt[k+1];p++){
        ll cs=c3+cub[p];            // = 6T
        if(cs%6) continue; ll T=cs/6;
        if(T<-w||T>w) continue;
        hit[(S-Smin)*W+(T+w)]=1;
      }
    }
  }
  ll badS=0; ll first=-1;
  for(ll S=Smin;S<=Smax;S++){ ll miss=0; for(ll t=0;t<W;t++) if(!hit[(S-Smin)*W+t]) miss++;
    if(miss){ badS++; if(first<0) first=S; if(badS<=6) printf("  S=%lld misses %lld of %lld T-values\n",S,miss,W); } }
  { ll totmiss=0; for(ll q=0;q<nS*W;q++) if(!hit[q]) totmiss++; printf("  missing fraction of (S,T) pairs in window: %.4f\n",(double)totmiss/(nS*W)); }
  printf("H=%lld r=%d S in [%lld,%lld], w=%lld: %lld S-values not T-complete (first %lld)\n",H,r,Smin,Smax,w,badS,first);
  return 0;
}
