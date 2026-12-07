// For members of the REPORT17 hole family whose (1,2,2)-repair quotient is == 1 mod 3, test the shot
// (i=1, j=1, row (1,1,2)): M2 = (n - Q(r))/H - (10H^2 - 4)/3, need M2 = x^2 + y^2 + 2z^2 with |x|,|y| <= H, |z| <= 2H.
// Usage: sub112 k count     (members r0 = h/64 + 64w, R0 == 6 mod 64 nearest target, + 64 z0)
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef long long ll; typedef __int128 LL;
static LL Q(LL x){ return (x*x*x-x)/6; }
static int box112(ll M,ll H){ // exists |x|,|y|<=H, |z|<=2H
  for(ll z=0;z<=2*H && 2*z*z<=M;z++){ ll N=M-2*z*z; if(N>2*H*H) continue;
    for(ll x=0;x<=H && x*x<=N;x++){ ll r=N-x*x; if(r>H*H) continue; ll y=(ll)sqrtl((long double)r); while(y*y>r)y--; while((y+1)*(y+1)<=r)y++; if(y*y==r) return 1; } }
  return 0; }
int main(int argc,char**argv){
  int k=atoi(argv[1]); int cnt=atoi(argv[2]); ll h=1LL<<k, H=h/2; int tested=0, cov=0, mod3[3]={0};
  for(int w=0; tested<cnt && w<100000; w++) for(int z0=-50; z0<=50 && tested<cnt; z0++){
    LL r0=h/64+64*w; long double base=(long double)17/16*h*h-(long double)Q(r0)/h; LL R0=(LL)llroundl(base); R0+=((6-R0)%64+64)%64; R0+=64*(LL)z0;
    LL n=Q(r0)+(LL)h*R0; LL r=r0+h; LL R=(n-Q(r))/H;
    LL M122=R-(17*(LL)H*H-5)/3; if(M122%3!=1) continue;
    LL M112=R-(10*(LL)H*H-4)/3; tested++; mod3[(int)(M112%3)]++;
    if(box112((ll)M112,H)) cov++; else if(tested-cov<=3) printf("  uncovered: n=%lld M112=%lld (M112/H^2=%.4f)\n",(ll)n,(ll)M112,(double)M112/((double)H*H));
  }
  printf("k=%d (H^2 mod 9 = %lld): %d members with M122 == 1 mod 3; (1,1,2) shot box-representable for %d; M112 mod 3 counts %d %d %d\n",k,(H%9)*(H%9)%9,tested,cov,mod3[0],mod3[1],mod3[2]);
  return 0; }
