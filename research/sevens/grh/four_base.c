/* Exact check: every n in [343868, LIM] is a sum of at most 4 tetrahedral numbers (Q(x)=(x^3-x)/6).
   Bitset: S1 -> S2 -> S3 -> S4 by OR-shifts over all tetrahedral numbers <= LIM. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef uint64_t u64;
static void orshift(u64 *dst, const u64 *src, long nw, long sh){
  long ws=sh>>6, bs=sh&63;
  for(long i=nw-1;i>=ws;i--){ u64 v=src[i-ws]<<bs; if(bs&&i-ws-1>=0) v|=src[i-ws-1]>>(64-bs); dst[i]|=v; }
}
int main(int argc,char**argv){
  long LIM=atol(argv[1]); long nb=LIM+1, nw=(nb+63)/64;
  long t[20000]; int k=0; for(long x=2;;x++){ long q=(x*x*x-x)/6; if(q>LIM)break; t[k++]=q; }
  u64 *S=calloc(nw,8), *T=calloc(nw,8); S[0]=1;
  for(int lev=1;lev<=4;lev++){ memcpy(T,S,nw*8); for(int i=0;i<k;i++) orshift(T,S,nw,t[i]); u64*z=S;S=T;T=z;
    if(nb%64) S[nw-1]&=(~0ULL)>>(64-nb%64); }
  long miss=0, last=-1;
  for(long n=343868;n<=LIM;n++) if(!((S[n>>6]>>(n&63))&1)){miss++; last=n;}
  printf("LIM=%ld tets=%d missing_in_[343868,LIM]=%ld last=%ld\n",LIM,k,miss,last);
  return 0;
}
