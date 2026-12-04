// Monte Carlo with EXACT local criteria (all primes dividing 2*coefficients), forms read from file.
// usage: mcx formsfile X(=log10) N seed      or   mcx formsfile n
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
typedef __int128 i128;
#define MAXF 4000
int NF, FT[MAXF][3]; long FK[MAXF][3]; long LA[MAXF][3]; int LS[MAXF]; long LE[MAXF]; int NP[MAXF]; long PR[MAXF][8];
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
static unsigned char T2[8][8][8][8][8]; // [a0%8][a1%8][a2%8][N%8][L0 mask] -> exists x mod 8 with some i in L0 odd
static long legendre(long a,long p){ a%=p; if(a<0)a+=p; if(a==0) return 0; long r=1,b=a,e=(p-1)/2; while(e){ if(e&1) r=r*b%p; b=b*b%p; e>>=1;} return r==1?1:-1; }
static int locrep(long a0,long a1,long a2,i128 N,long p){
  long a[3]={a0,a1,a2};
  if(N==0) return 1;
  for(int guard=0;guard<400;guard++){
    int L0[3],nl=0; for(int i=0;i<3;i++) if(a[i]%p) L0[nl++]=i;
    if(p==2){ int mask=0; for(int k=0;k<nl;k++) mask|=1<<L0[k];
      if(nl && T2[a[0]&7][a[1]&7][a[2]&7][(int)(N&7)][mask]) return 1; }
    else {
      long Np=(long)modp(N,p);
      if(nl==3) return 1;
      if(nl==2){ if(Np) return 1; long d=-(a[L0[0]]%p)*(a[L0[1]]%p)%p; if(legendre(d,p)==1) return 1; }
      if(nl==1){ if(Np){ long inv=1,b=a[L0[0]]%p,e=p-2; while(e){ if(e&1) inv=inv*b%p; b=b*b%p; e>>=1;} if(legendre(Np*inv%p,p)==1) return 1; } }
    }
    if(modp(N,p)) return 0;
    if(nl==0){ for(int i=0;i<3;i++) a[i]/=p; N/=p; continue; }
    for(int i=0;i<3;i++) a[i]= (a[i]%p)? a[i]*p : a[i]/p; N/=p;
  }
  return 0;
}
static int certified(int f,i128 K){
  i128 N=LS[f]*K+LE[f];
  for(int k=0;k<NP[f];k++) if(!locrep(LA[f][0],LA[f][1],LA[f][2],N,PR[f][k])) return 0;
  return 1;
}
static void roots(i128 n,int M,i128 out[3]){
  for(int j=0;j<3;j++){ i128 t=0,p=1;
    for(int e=1;e<M;e++){ i128 m=p*3; int found=0;
      for(int d=0;d<3;d++){ i128 tt=t+d*p; i128 w=3*tt+j; if(modp(Qf(w)-n,m)==0){t=tt;found=1;break;} }
      if(!found){fprintf(stderr,"root fail\n");exit(1);} p=m; }
    out[j]=3*t+j; }
}
long nwin;
int count_opts(i128 n,int verbose){
  int bmax=0; i128 r=1; while(r*r*r*27<=48*n){ r*=3; bmax++; }
  i128 om[3]; roots(n,bmax+2,om);
  int cnt=0; r=1; nwin=0;
  for(int b=1;b<=bmax;b++){ r*=3;
    for(int f=0;f<NF;f++){ i128 C=constF(f,r); i128 N=n-C; if(N<0) continue;
      i128 cp=capF(f,r); i128 lo=N-cp*r; i128 wlo= lo>0? icbrt(6*lo)-2:0; if(wlo<0) wlo=0; i128 whi=icbrt(6*N)+2;
      for(int j=0;j<3;j++){ i128 rho=modp(om[j],r); i128 w=rho; if(w<wlo) w+=((wlo-w)/r)*r;
        for(;w<=whi;w+=r){ i128 D=N-Qf(w); if(D%r) continue; i128 K=D/r; if(K<0||K>cp) continue; nwin++;
          if(certified(f,K)){ cnt++; if(verbose) printf("  b=%d f=%d j=%d\n",b,f,j); } } } } }
  return cnt;
}
static void pr(i128 x){ char buf[64]; int i=63; buf[i]=0; if(x==0){printf("0");return;} while(x>0){ buf[--i]='0'+(int)(x%10); x/=10;} printf("%s",buf+i); }

int main(){ 
  for(int a0=0;a0<8;a0++)for(int a1=0;a1<8;a1++)for(int a2=0;a2<8;a2++)for(int N=0;N<8;N++)for(int m=0;m<8;m++){
    int ok=0; for(int x0=0;x0<8&&!ok;x0++)for(int x1=0;x1<8&&!ok;x1++)for(int x2=0;x2<8&&!ok;x2++){
      int xs[3]={x0,x1,x2}; int odd=0; for(int i=0;i<3;i++) if((m>>i&1)&&(xs[i]&1)) odd=1;
      if(odd && ((a0*x0*x0+a1*x1*x1+a2*x2*x2-N)%8+8)%8==0) ok=1; }
    T2[a0][a1][a2][N][m]=ok; }
  long a0,a1,a2,N,p; while(scanf("%ld %ld %ld %ld %ld",&a0,&a1,&a2,&N,&p)==5) printf("%d\n",locrep(a0,a1,a2,(i128)N,p)); }
