// Exhaustive test of the extended box statement on the class M == 1 mod 3:
//   H^2 < M <= 3H^2/2, M == 2 mod 4, M == 1 mod 3:  is there x even, |x| <= H, with (M - x^2) = U^2+V^2 (U,V odd)?
//   (then y,z = (U+-V)/2 satisfy |y|,|z| <= 2H automatically).  Also checks the classes M == 0,2 mod 3 (the lemma).
// Usage: class1 Hmax
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef long long ll;
int main(int argc,char**argv){
  int Hmax=atoi(argv[1]); ll L=(ll)3*Hmax*Hmax/2+10;
  unsigned char*s2=calloc(L+1,1);           // s2[m]=1 iff m is a sum of two squares
  for(ll a=0;a*a<=L;a++) for(ll b=a;a*a+b*b<=L;b++) s2[a*a+b*b]=1;
  ll fail1=0,fail02=0,lastH=-1,tested=0; int shown=0;
  for(ll H=1;H<=Hmax;H++){
    for(ll M=H*H+1;2*M<=3*H*H;M++){
      if(M%4!=2) continue; tested++;
      int ok=0; for(ll x=0;x<=H && x*x<=M;x+=2){ if(s2[M-x*x]){ ok=1; break; } }
      if(!ok){ if(M%3==1){ fail1++; lastH=H; if(shown<12){ printf("no box representation: H=%lld M=%lld (M/H^2=%.4f)\n",H,M,(double)M/(H*H)); shown++; } } else fail02++; }
    }
  }
  printf("H<=%d: %lld values M==2 mod 4 tested; failures with M==1 mod 3: %lld (largest H with a failure: %lld); failures with M!=1 mod 3: %lld\n",Hmax,tested,fail1,lastH,fail02);
  return 0;
}
