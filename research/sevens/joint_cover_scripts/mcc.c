// Fast exact Monte Carlo: for random n, count certified options over all scales/forms/roots/lifts.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include "forms.h"
typedef __int128 i128;
static i128 Qf(i128 x){ return (x*x*x-x)/6; }
static i128 constF(int f,i128 r){ i128 C=0; for(int i=0;i<3;i++){ i128 k=FK[f][i];
  if(FT[f][i]){ i128 s=k*r; C+=(s*s*s-s)/24;} else { i128 R=k*r; C+=(R*R*R-R)/3; } } return C; }
static i128 capF(int f,i128 r){ i128 m=-1; for(int i=0;i<3;i++){ i128 k=FK[f][i],v;
  if(FT[f][i]){ i128 x=(k*r-1)/2; v=k*(x*(x+1)/2);} else v=k*(k*r)*(k*r); if(m<0||v<m) m=v;} return m; }
static i128 icbrt(i128 x){ if(x<=0) return 0; double d=(double)x; i128 y=(i128)__builtin_cbrt(d);
  while(y>0 && y*y*y>x) y--; while((y+1)*(y+1)*(y+1)<=x) y++; return y; }
static i128 modp(i128 a,i128 m){ a%=m; if(a<0)a+=m; return a; }
static uint64_t s[2]={0x12345678abcdefULL,0x9e3779b97f4a7c15ULL};
static uint64_t rng(void){ uint64_t s1=s[0]; const uint64_t s0=s[1]; s[0]=s0; s1^=s1<<23; s[1]=s1^s0^(s1>>17)^(s0>>26); return s[1]+s0; }
static unsigned char c2[NF][128], c3[NF][729];
// 3-adic roots of Q(w)=n mod 3^M by digit lifting
static void roots(i128 n,int M,i128 out[3]){
  for(int j=0;j<3;j++){ i128 t=0,p=1; // w=3t+j ; determine t digit by digit
    for(int e=1;e<M;e++){ i128 m=p*3; int found=0;
      for(int d=0;d<3;d++){ i128 tt=t+d*p; i128 w=3*tt+j; if(modp(Qf(w)-n,m)==0){t=tt;found=1;break;} }
      if(!found){fprintf(stderr,"root fail\n");exit(1);} p=m; }
    out[j]=3*t+j; }
}
int count_opts(i128 n,int verbose){
  int M=1; i128 p27=27; while(p27<=8*n){M++;p27*=27;}
  // roots mod 3^(bmax+1) suffice; bmax: r^3 <= 48 n
  int bmax=0; i128 r=1; while(r*r*r*27<=48*n){ r*=3; bmax++; }
  i128 om[3]; roots(n,bmax+2,om);
  int cnt=0; r=1;
  for(int b=1;b<=bmax;b++){ r*=3;
    for(int f=0;f<NF;f++){ i128 C=constF(f,r); i128 N=n-C; if(N<0) continue;
      i128 cp=capF(f,r); i128 lo=N-cp*r; i128 wlo= lo>0? icbrt(6*lo)-2:0; if(wlo<0) wlo=0; i128 whi=icbrt(6*N)+2;
      for(int j=0;j<3;j++){ i128 rho=modp(om[j],r); i128 w=rho; if(w<wlo) w+=((wlo-w)/r)*r;
        for(;w<=whi;w+=r){ i128 D=N-Qf(w); if(D%r) continue; i128 K=D/r; if(K<0||K>cp) continue;
          if(c2[f][(int)(K%128)] && c3[f][(int)(K%729)]){ cnt++; if(verbose) printf("  b=%d f=%d j=%d K=%lld\n",b,f,j,(long long)(K%1000000000000LL)); } } } } }
  return cnt;
}
static void pr(i128 x){ char buf[64]; int i=63; buf[i]=0; if(x==0){printf("0");return;} while(x>0){ buf[--i]='0'+(int)(x%10); x/=10;} printf("%s",buf+i); }
int main(int argc,char**argv){
  for(int f=0;f<NF;f++){ for(int i=0;i<128;i++) c2[f][i]=C2S[f][i]=='1'; for(int i=0;i<729;i++) c3[f][i]=C3S[f][i]=='1'; }
  if(argc==2){ i128 n=0; for(char*p=argv[1];*p;p++) n=n*10+(*p-'0'); printf("%d\n",count_opts(n,0)); return 0; }
  double lo=atof(argv[1]); long N=atol(argv[2]); s[0]^=atol(argv[3])*0x9E3779B97F4A7C15ULL; for(int i=0;i<20;i++) rng();
  // n uniform in [X, 27X), X = 10^lo
  i128 X=1; for(int i=0;i<(int)lo;i++) X*=10;
  long hist[22]={0};
  for(long it=0;it<N;it++){ i128 u=((i128)rng()<<64)|rng(); if(u<0)u=-u; i128 n=X+u%(26*X);
    int c=count_opts(n,0); hist[c>20?20:c]++;
    if(c<=1){ printf("LOW %d n=",c); pr(n); printf("\n"); fflush(stdout);} }
  printf("X=1e%d N=%ld hist:",(int)lo,N); for(int i=0;i<=20;i++) printf(" %d:%ld",i,hist[i]); printf("\n");
}
