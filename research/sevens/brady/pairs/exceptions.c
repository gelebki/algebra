// Exact list of m <= X NOT represented (ordinary representation, x,y,z any integers) by F = 83x^2+91y^2+99z^2,
// restricted to the eligible classes m == 2,3 (mod 4) and m == 2,3 (mod 5).   Usage: exceptions X
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef unsigned long long u64;
int main(int argc,char**argv){
  u64 X=strtoull(argv[1],0,10); u64 W=X/64+1;
  u64*bits=calloc(W,8); if(!bits){fprintf(stderr,"oom\n");return 1;}
  for(u64 x=0;83*x*x<=X;x++){ u64 ax=83*x*x;
    for(u64 y=0;ax+91*y*y<=X;y++){ u64 axy=ax+91*y*y;
      for(u64 z=0;axy+99*z*z<=X;z++){ u64 v=axy+99*z*z; bits[v>>6]|=1ULL<<(v&63); } } }
  u64 cnt=0;
  for(u64 m=1;m<=X;m++){
    int r4=m%4, r5=m%5; if(!((r4==2||r4==3)&&(r5==2||r5==3))) continue;
    if(!((bits[m>>6]>>(m&63))&1)){ printf("%llu %d %d\n",m,r4,r5); cnt++; }
  }
  fprintf(stderr,"X=%llu: %llu eligible exceptions\n",X,cnt);
  return 0; }
