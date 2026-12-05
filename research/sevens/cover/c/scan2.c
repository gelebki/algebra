/* Scan lambda0 = off + step*j (lambda0 = 0 mod 2^11, = R0 mod 81) in the f0 window; Omega0 = lambda0 + H*(32+I0).
   Report lambda0 whose 2-adic partner roots satisfy the cell-1853 surviving-state constraints. a = 59. */
#include <stdio.h>
#include <stdlib.h>
typedef unsigned __int128 u128;
static u128 isqrt2(u128 x){ /* y with x*y^2 = 1 mod 2^126, x = 1 mod 8 */
  u128 y=1; for(int i=0;i<8;i++){ u128 e=1-x*y*y; y=y+y*(e>>1);} return y; }
int main(int argc,char**argv){
  int a=59; u128 H=(u128)1<<a; int K=a+16; u128 MK=((u128)1<<K)-1;
  unsigned long long j0=strtoull(argv[1],0,10), nj=strtoull(argv[2],0,10);
  double f0a=0.741455078125,fpa=0.9302978515625,fpb=0.93115234375;
  int I0=25,Ip=14,Im=23,Zp=19,RP=61;
  u128 step=(u128)2048*81, off=(u128)atoll(argv[3]);   /* off = lambda0 residue mod step */
  u128 lo=(u128)(f0a*(double)((unsigned long long)1<<52))<<(a-52);
  u128 start=lo-((lo-off)%step)+step;
  u128 pa=(u128)(fpa*(double)((unsigned long long)1<<52))<<(a-52), pb=(u128)(fpb*(double)((unsigned long long)1<<52))<<(a-52);
  long hits=0;
  for(unsigned long long j=j0;j<j0+nj;j++){
    u128 lam0=start+step*(u128)j;
    u128 w0=(lam0+H*(u128)(32+I0))&MK; u128 s=w0>>1;
    u128 x=1-3*s*s; u128 y=isqrt2(x); u128 R=x*y;
    u128 r1=(0-s+R)&MK, r2=(0-s-R)&MK, wp,wm;
    if((r1&3)==1){wp=r1;wm=r2;} else {wp=r2;wm=r1;}
    u128 lp=wp&(H-1); if(lp<pa||lp>pb) continue;
    if((int)((wp>>a)&31)!=Ip) continue;
    if((int)((wp>>(a+5))&31)!=Zp) continue;
    if((int)((wm>>a)&31)!=Im) continue;
    if((int)(lp%81)!=RP) continue;
    unsigned long long hi=(unsigned long long)(lam0>>64), lw=(unsigned long long)lam0;
    printf("%llu %llu\n",hi,lw); fflush(stdout); hits++;
  }
  fprintf(stderr,"done hits %ld\n",hits); return 0; }
