// Exact check of the Dickson-Jones criterion for G = 3x^2 + 4y^2 + 4z^2 (Doyle et al., Integers 2016?, Table 1 row 89):
// a positive M is represented iff M == 0,3 (mod 4) and M != 9^s (9t+6).   Usage: crit344 X
#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long u64;
static int excluded(u64 M){ if(M%4==1||M%4==2) return 1; while(M%9==0) M/=9; return M%9==6; }
int main(int argc,char**argv){ u64 X=strtoull(argv[1],0,10); unsigned char*b=calloc(X/8+1,1);
  for(u64 x=0;3*x*x<=X;x++) for(u64 y=0;3*x*x+4*y*y<=X;y++) for(u64 z=0;3*x*x+4*y*y+4*z*z<=X;z++){ u64 v=3*x*x+4*y*y+4*z*z; b[v>>3]|=1<<(v&7); }
  u64 bad1=0,bad2=0; for(u64 M=1;M<=X;M++){ int rep=(b[M>>3]>>(M&7))&1; int ex=excluded(M);
    if(rep&&ex){ if(bad1<5) printf("represented but excluded: %llu\n",M); bad1++; }
    if(!rep&&!ex){ if(bad2<5) printf("NOT represented but allowed: %llu\n",M); bad2++; } }
  printf("1 <= M <= %llu: represented-but-excluded %llu, allowed-but-not-represented %llu\n",X,bad1,bad2); return 0; }
