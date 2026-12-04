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
// options at a single scale b
static int scale_count(i128 n,int b){
  i128 r=1; for(int i=0;i<b;i++) r*=3;
  i128 om[3]; roots(n,b+2,om); int cnt=0;
  for(int f=0;f<NF;f++){ i128 C=constF(f,r); i128 N=n-C; if(N<0) continue;
    i128 cp=capF(f,r); i128 lo=N-cp*r; i128 wlo= lo>0? icbrt(6*lo)-2:0; if(wlo<0) wlo=0; i128 whi=icbrt(6*N)+2;
    for(int j=0;j<3;j++){ i128 rho=modp(om[j],r); i128 w=rho; if(w<wlo) w+=((wlo-w)/r)*r;
      for(;w<=whi;w+=r){ i128 D=N-Qf(w); if(D%r) continue; i128 K=D/r; if(K<0||K>cp) continue;
        if(certified(f,K)) return 1; } } }
  return 0;
}

static int scale_full(i128 n,int b){
  i128 r=1; for(int i=0;i<b;i++) r*=3;
  i128 om[3]; roots(n,b+2,om); int cnt=0;
  for(int f=0;f<NF;f++){ i128 C=constF(f,r); i128 N=n-C; if(N<0) continue;
    i128 cp=capF(f,r); i128 lo=N-cp*r; i128 wlo= lo>0? icbrt(6*lo)-2:0; if(wlo<0) wlo=0; i128 whi=icbrt(6*N)+2;
    for(int j=0;j<3;j++){ i128 rho=modp(om[j],r); i128 w=rho; if(w<wlo) w+=((wlo-w)/r)*r;
      for(;w<=whi;w+=r){ i128 D=N-Qf(w); if(D%r) continue; i128 K=D/r; if(K<0||K>cp) continue;
        if(certified(f,K)) cnt++; } } }
  return cnt;
}
static i128 M3,P2,n0,inv; static int L,DEP,bmax; static long nodes,maxnodes;
static i128 mk(i128 low){ i128 d=modp(low-n0,M3); d=modp(d*inv,M3); return n0+P2*d; }
static i128 mulmod(i128 a,i128 b,i128 m){ return modp(a*b,m); }
static i128 rec(int l,i128 low,i128 p3l){
  if(++nodes>maxnodes) return -1;
  int b=l-DEP;
  if(b>=1){ i128 n=mk(low); if(scale_count(n,b)) return 0; if(b>=bmax) return n; }
  int dg[3]={0,1,2}; for(int i=2;i>0;i--){ int k=rng()%(i+1); int t=dg[i]; dg[i]=dg[k]; dg[k]=t; }
  for(int i=0;i<3;i++){ i128 res=rec(l+1,low+dg[i]*p3l,p3l*3); if(res!=0) return res; }
  return 0;
}
static i128 inverse(i128 a,i128 m){ i128 t=0,nt=1,r=m,nr=modp(a,m); while(nr){ i128 q=r/nr,tmp=t-q*nt; t=nt; nt=tmp; tmp=r-q*nr; r=nr; nr=tmp;} return modp(t,m); }

static i128 POP[2][400000];
static i128 beam(long cap){
  int cur=0; long np=1; POP[0][0]=0; i128 p3l=1;
  for(int l=0;;l++){
    // extend by digit l
    long nn=0; int nxt=1-cur;
    for(long i=0;i<np;i++) for(int d=0;d<3;d++){ i128 low=POP[cur][i]+d*p3l;
      int b=l+1-DEP; int ok=1;
      if(b>=1){ i128 n=mk(low); nodes++; if(scale_count(n,b)) ok=0; else if(b>=bmax) return n; }
      if(ok){ if(nn<cap) POP[nxt][nn++]=low; else { long k=rng()%(nn+1); if(k<cap) POP[nxt][k]=low; } } }
    p3l*=3; cur=nxt; np=nn;
    if(l+1-DEP>=1){ printf("  digit %d scale %d survivors %ld\n",l,l+1-DEP,np); fflush(stdout);} 
    if(np==0) return 0;
  }
}
int main(int argc,char**argv){
  for(int a0=0;a0<8;a0++)for(int a1=0;a1<8;a1++)for(int a2=0;a2<8;a2++)for(int N=0;N<8;N++)for(int m=0;m<8;m++){
    int ok=0; for(int x0=0;x0<8&&!ok;x0++)for(int x1=0;x1<8&&!ok;x1++)for(int x2=0;x2<8&&!ok;x2++){
      int xs[3]={x0,x1,x2}; int odd=0; for(int i=0;i<3;i++) if((m>>i&1)&&(xs[i]&1)) odd=1;
      if(odd && ((a0*x0*x0+a1*x1*x1+a2*x2*x2-N)%8+8)%8==0) ok=1; }
    T2[a0][a1][a2][N][m]=ok; }
  FILE*fp=fopen(argv[1],"r"); NF=0; int t0,t1,t2; long k0,k1,k2;
  while(fscanf(fp,"%d %ld %d %ld %d %ld",&t0,&k0,&t1,&k1,&t2,&k2)==6){ int f=NF++;
    FT[f][0]=t0;FT[f][1]=t1;FT[f][2]=t2; FK[f][0]=k0;FK[f][1]=k1;FK[f][2]=k2;
    int anyT=t0||t1||t2; LS[f]=anyT?8:1; LE[f]=0;
    for(int i=0;i<3;i++){ LA[f][i]= anyT ? (FT[f][i]?FK[f][i]:8*FK[f][i]) : FK[f][i]; if(FT[f][i]) LE[f]+=FK[f][i]; }
    NP[f]=0; PR[f][NP[f]++]=2; long m=LA[f][0]*LA[f][1]*LA[f][2]; while(m%2==0) m/=2;
    for(long q=3;q*q<=m;q+=2) if(m%q==0){ PR[f][NP[f]++]=q; while(m%q==0) m/=q; } if(m>1) PR[f][NP[f]++]=m; }
  if(!strcmp(argv[2],"anneal")){ double l1=atof(argv[3]),l2=atof(argv[4]); long iters=atol(argv[5]); s[0]^=atol(argv[6])*0x9E3779B97F4A7C15ULL; for(int i=0;i<20;i++) rng();
    int b=14; i128 R=1; for(int i=0;i<3*b;i++) R*=3; i128 A=(i128)(l1*1e6)*R/1000000, Bn=(i128)(l2*1e6)*R/1000000;
    for(int rep=0;rep<1000000;rep++){
      i128 u=((i128)rng()<<64)|rng(); if(u<0)u=-u; i128 n=A+u%(Bn-A); int c=scale_full(n,b); double T=2.0;
      for(long it=0;it<iters && c>0;it++){ double e=(rng()>>11)*(1.0/9007199254740992.0)*__builtin_log((double)n/1e3); i128 X=(i128)__builtin_exp(e)+1;
        i128 v=((i128)rng()<<64)|rng(); if(v<0)v=-v; i128 d=v%(2*X+1)-X; i128 n2=n+d; if(n2<A||n2>Bn) continue;
        int c2=scale_full(n2,b); if(c2<=c || (rng()%1000000)<1000000*__builtin_exp((c-c2)/T)){ n=n2; c=c2; }
        T*=0.9995; if(T<0.05)T=0.05; }
      if(c==0){ printf("BAD lambda=%.4f n=",(double)(n/(R/1000000))/1e6); pr(n); printf("\n"); } else printf("rep %d best end %d\n",rep,c); fflush(stdout); }
    return 0; }
  if(!strcmp(argv[2],"single")){ double l1=atof(argv[3]),l2=atof(argv[4]); long ns=atol(argv[5]); int b=14; s[0]^=atol(argv[6])*0x9E3779B97F4A7C15ULL; for(int i=0;i<20;i++) rng();
    i128 R=1; for(int i=0;i<3*b;i++) R*=3; long bad=0; double lr=__builtin_log(l2/l1);
    for(long i=0;i<ns;i++){ double L=l1*__builtin_exp(lr*((rng()>>11)*(1.0/9007199254740992.0))); i128 u=((i128)rng()<<64)|rng(); if(u<0)u=-u; i128 n=(i128)(L*1e6)*R/1000000 + u%(R/1000000);
      if(!scale_count(n,b)){ bad++; printf("BAD lambda=%.5f n=",L); pr(n); printf("\n"); fflush(stdout);} if((i+1)%200000==0){printf("progress %ld bad %ld\n",i+1,bad); fflush(stdout);} }
    printf("done %ld bad %ld\n",ns,bad); return 0; }
  if(!strcmp(argv[2],"prof")){ int ns=atoi(argv[3]); int b=14; i128 R=1; for(int i=0;i<3*b;i++) R*=3;
    for(double L=0.1; L<3e5; L*=1.08){ long bad=0; for(int i=0;i<ns;i++){ i128 u=((i128)rng()<<64)|rng(); if(u<0)u=-u; i128 n=(i128)(L*1e6)*R/1000000 + u%(R/1000); if(!scale_count(n,b)) bad++; }
      printf("%.4f %.5f\n",L,(double)bad/ns); fflush(stdout);} return 0; }
  double lam=atof(argv[2]); int B=atoi(argv[3]); int s0=atoi(argv[4]), s1=atoi(argv[5]); maxnodes=atol(argv[6]); DEP=atoi(argv[7]);
  P2=1; for(int i=8;i<argc;i++) P2*=atol(argv[i]);
  i128 P=1; for(int i=0;i<B;i++) P*=27; i128 target=(i128)(lam*1e6)*P/1000000;
  bmax=0; { i128 r=1; while(r*r*r*27<=48*target){ r*=3; bmax++; } }
  L=bmax+DEP+2; M3=1; for(int i=0;i<L;i++) M3*=3;
  if(M3*P2*1000>target){ printf("modulus too large\n"); return 1; }
  for(int sd=s0;sd<s1;sd++){ s[0]=0x12345678abcdefULL^(sd*0x9E3779B97F4A7C15ULL); s[1]=0x9e3779b97f4a7c15ULL+sd; for(int i=0;i<20;i++) rng();
    i128 u=((i128)rng()<<64)|rng(); if(u<0)u=-u; n0=target+u%(M3*P2); inv=inverse(P2,M3); nodes=0;
    i128 res= maxnodes<0 ? beam(-maxnodes) : rec(0,0,1);
    if(res>0){ printf("seed %d FOUND n=",sd); pr(res); printf(" nodes=%ld full_count=%d\n",nodes,count_opts(res,0)); }
    else printf("seed %d none (nodes %ld)\n",sd,nodes);
    fflush(stdout); }
}
