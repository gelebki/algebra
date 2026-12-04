// Fix n = R^3 (+offset). Family: primes r in [(n/2)^{1/3}, (12n/17)^{1/3}] with elementary window containing n, auto delta,
// w in [0,r), z in [0,(r-1)/2] unique sqrt. For each prime m (3 mod 4 and all), compute
//   A_m = #{K : m | K},  Main_m = sum_r c_r * rho_r(m)/m^2 (exact per-r local factor),  E(m)=A_m-Main_m,
//   S2(m) = sum_r E_r(m)^2  (E_r per-center error).  Output per m.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef long long ll; typedef __int128 i128;
static ll Qf(ll w){return (w*w*w-w)/6;}
static int isprime(ll p){if(p<2)return 0;for(ll q=2;q*q<=p;q++)if(p%q==0)return 0;return 1;}
int main(int argc,char**argv){
  ll n=atoll(argv[1]); ll MMAX=atoll(argv[2]);
  ll rlo=(ll)cbrt(n/2.0)-2, rhi=(ll)cbrt(12.0*n/17)+2;
  int nr=0; ll rs[5000]; ll *Ks[5000]; int nk[5000];
  for(ll r=rlo;r<=rhi;r++){ if(!isprime(r)||r<5)continue; ll d=(r%4==1)?1:-1;
    ll A=r*r*(r+d)+Qf(r-1)+(r+d)*((r-1)/2)*((r-1)/2), B=r*r*(r+d)+r*r*r; if(n<A||n>B)continue;
    ll*sq=malloc(r*sizeof(ll)); for(ll a=0;a<r;a++)sq[a]=-1; for(ll z=(r-1)/2;z>=0;z--)sq[z*z%r]=z;
    ll N=n-r*r*(r+d); Ks[nr]=malloc(r*sizeof(ll)); int c=0;
    for(ll w=0;w<r;w++){ ll a=((N-Qf(w))%r+r)%r; if(d==-1)a=(r-a)%r; ll z=sq[a]; if(z<0)continue; ll K=(N-Qf(w)-(r+d)*z*z)/r; Ks[nr][c++]=K; }
    nk[nr]=c; rs[nr]=r; nr++; free(sq);}
  ll X=0; for(int i=0;i<nr;i++)X+=nk[i];
  fprintf(stderr,"n=%lld centers=%d [%lld..%lld] X=%lld\n",n,nr,rs[0],rs[nr-1],X);
  char*chi=malloc(MMAX+1); // reused per m: chi table
  for(ll m=3;m<=MMAX;m++){ if(!isprime(m))continue;
    // legendre table mod m
    for(ll a=0;a<m;a++)chi[a]=-1; chi[0]=0; for(ll x=1;x<m;x++)chi[x*x%m]=1;
    ll*qm=malloc(m*sizeof(ll)); for(ll w=0;w<m;w++)qm[w]=(ll)(((i128)w*w*w-w)/6%m);
    double main=0,S2=0; ll Atot=0;
    for(int i=0;i<nr;i++){ ll r=rs[i],d=(r%4==1)?1:-1; ll e=((r+d)%m+m)%m; ll c=((n-(i128)r*r*(r+d))%m+m)%m; ll rho;
      if(m==r){rho=-1;} 
      if(e==0){ ll cnt=0; for(ll w=0;w<m;w++) if(qm[w]==c)cnt++; rho=m*cnt; }
      else { ll s=0; for(ll w=0;w<m;w++) s+=chi[((c-qm[w])%m+m)%m]; rho=m+(chi[e]==1?1:-1)*s; }
      double mi=(double)nk[i]*rho/((double)m*m); ll Ai=0; for(int k=0;k<nk[i];k++) if(Ks[i][k]%m==0)Ai++;
      main+=mi; Atot+=Ai; S2+=(Ai-mi)*(Ai-mi); }
    printf("%lld %d %lld %.3f %.3f %.3f\n",m,(int)(m%4),Atot,main,Atot-main,sqrt(S2));
    free(qm);}
}
