
#include <bits/stdc++.h>
using namespace std;using U=uint64_t;using I=__int128_t;
constexpr int G=32768, K0=30, MaxForms=104;
int mod64(int64_t a,int m){int z=a%m;return z<0?z+m:z;}
int mod(I a,int m){int z=a%m;return z<0?z+m:z;}
int power(int p,int a){int r=1;while(a--)r*=p;return r;}
int powm(int a,int k,int m){long long r=1;for(;k;k>>=1){if(k&1)r=r*a%m;a=(long long)a*a%m;}return r;}
I cub(I a){return a*a*a;}
using Mask=array<U,4>;
constexpr Mask ALL={~U(0),~U(0),~U(0),~U(0)};
static bool nonempty(Mask a){return a[0]|a[1]|a[2]|a[3];}
struct Box{int rl,rh,nl,nh;};
struct Form{int id,a,b,c,A,B,cap,den=1,cond=0;array<vector<uint8_t>,12> odd;array<bool,12> nonempty3{}, all3{};vector<uint8_t> two,five,five25,seven;};
static const int raw[][4]={
{1,1,1,1},
{2,1,1,2},
{3,1,1,3},
{5,1,1,4},
{6,1,2,2},
{7,1,1,5},
{9,1,1,6},
{10,1,2,3},
{12,1,1,8},
{13,1,2,4},
{16,1,1,9},
{18,1,3,3},
{20,1,2,5},
{22,1,1,12},
{23,1,2,6},
{24,1,3,4},
{26,2,2,3},
{31,1,1,16},
{32,1,2,8},
{33,1,4,4},
{37,1,3,6},
{38,2,3,3},
{39,1,2,10},
{45,1,1,24},
{46,1,4,6},
{52,1,5,5},
{54,1,3,9},
{61,1,3,10},
{62,1,2,16},
{63,1,4,8},
{70,1,3,12},
{71,1,6,6},
{72,2,3,6},
{74,3,3,4},
{77,1,5,8},
{81,1,4,12},
{85,2,3,8},
{89,3,4,4},
{92,1,5,10},
{94,1,3,18},
{95,1,6,9},
{96,2,3,9},
{101,2,5,6},
{105,1,2,32},
{106,1,4,16},
{108,1,8,8},
{114,2,3,12},
{115,3,3,8},
{126,1,9,9},
{130,1,3,30},
{132,1,4,24},
{133,1,6,16},
{140,2,5,10},
{163,1,5,25},
{165,1,8,16},
{176,1,4,36},
{177,1,12,12},
{178,1,6,24},
{181,3,4,12},
{190,2,5,15},
{194,2,6,15},
{200,1,8,24},
{205,3,8,8},
{214,1,5,40},
{217,1,9,24},
{237,1,16,16},
{238,1,8,32},
{246,2,3,48},
{247,3,8,12},
{252,1,10,30},
{255,1,8,40},
{271,1,16,24},
{292,3,4,36},
{311,5,6,15},
{315,1,8,64},
{329,3,8,24},
{330,1,24,24},
{355,1,16,48},
{375,3,10,30},
{378,5,8,24},
{396,3,8,48},
{433,5,8,40},
{437,1,24,72},
{440,8,9,24},
{445,3,8,72},
{476,3,16,48},
{490,8,15,24},
{536,1,40,120},
{565,1,48,144},
{608,3,40,120},
{43,1,1,21},
{104,3,3,7},
{189,3,7,7},
{198,1,9,21},
{305,1,21,21},
{419,3,7,63}
};
vector<uint8_t> local(const Form&f,int p,int N){
 vector<uint8_t> out(N);
 int cf[]={f.a,f.b,f.c};
 for(int pivot=0;pivot<3;pivot++){
  int a=cf[pivot],v=1;while(a%p==0){a/=p;v*=p;}
  int m=v*(p==2?8:p);if(m>N)continue;
  vector<int> sq[3];
  for(int z=0;z<3;z++){
   vector<char> mask(m);for(int x=0;x<m;x++)if(z!=pivot||x%p)mask[(int64_t)cf[z]*x*x%m]=1;
   for(int x=0;x<m;x++)if(mask[x])sq[z].push_back(x);
  }
  vector<char> yes(m);
  for(int x:sq[0])for(int y:sq[1])for(int z:sq[2])yes[(x+y+z)%m]=1;
  for(int t=0;t<m;t++)if(yes[t])for(int up=m;up<=N;up*=p*p)
   for(int z=t*(up/m)%up;z<N;z+=up)out[z]=1;
 }
 return out;
}
vector<Form> forms;
static Mask masktab[21][11][MaxForms][64];
void init_mask(int maxa){
 for(int i=0,E=1;i<=20;i++,E*=2)for(int a=0,d=1;a<=maxa;a++,d*=3){
  int inv=0;while(inv*3*d%64!=1)++inv;
  for(size_t idx=0;idx<forms.size();idx++)for(int j=0;j<64;j++){
   auto &M=masktab[i][a][idx][j];const auto&f=forms[idx];
   int q=0;for(int z:{0,4,16,36}){for(int r=0;r<64;r++){int m=((3*(E%64)*r-j*(3*z-1)+d*f.B)*inv)&63;if(f.two[m])M[q]|=U(1)<<r;}q++;}
  }
 }
}
// Accepted pairs (r0 mod 5, R mod 5) for one immutable shot and k mod 4.
static uint32_t mask5tab[MaxForms][4][4][5][4];
void init_mask5(){
 for(size_t idx=0;idx<forms.size();++idx){
   const Form&f=forms[idx];if(f.five.empty())continue;
   for(int i=0,E=1;i<4;i++,E=2*E%5)for(int a=0,d=1;a<4;a++,d=3*d%5){
    int inv=1;while(inv*3*d%5!=1)++inv;
    for(int j=0;j<5;++j)for(int k=0;k<4;++k){
      const int p=powm(2,(k+4-i)%4,5);
      uint32_t s=0;
      for(int r=0;r<5;++r)for(int R=0;R<5;++R){
        const int M=mod64(int64_t(inv)*(3*E*R-j*(3*r*r-1)-6*p*j*j*r-4*p*p*j*j*j-int64_t(d)*(int64_t(f.A)*d*d*p*p-f.B)),5);
        if(f.five[M])s|=uint32_t(1)<<(5*r+R);
      }
      mask5tab[idx][i][a][j][k]=s;
    }
   }
 }
}
// A p=7 mask ranges over the 49 pairs (r0 mod 7,R mod 7).
// k mod 3 is fixed at ternary depth >=1, as 2 has order 3 mod 7.
static U mask7tab[MaxForms][3][6][7][3];
void init_mask7(){
 for(size_t idx=0;idx<forms.size();++idx){
   const Form&f=forms[idx];if(f.seven.empty())continue;
   for(int i=0,E=1;i<3;i++,E=2*E%7)for(int a=0,d=1;a<6;a++,d=3*d%7){
     int inv=1;while(inv*3*d%7!=1)++inv;
     for(int j=0;j<7;++j)for(int k=0;k<3;++k){
       const int p=powm(2,(k+3-i)%3,7);
       U t=0;
       for(int r=0;r<7;++r)for(int R=0;R<7;++R){
         const int M=mod64(int64_t(inv)*(3*E*R-j*(3*r*r-1)-6*p*j*j*r-4*p*p*j*j*j-int64_t(d)*(int64_t(f.A)*d*d*p*p-f.B)),7);
         if(f.seven[M])t|=U(1)<<(7*r+R);
       }
       mask7tab[idx][i][a][j][k]=t;
     }
   }
 }
}
bool universal3(const Form&f){
 int c[3]={f.a%3,f.b%3,f.c%3};unsigned char seen=0;
 for(unsigned b=1;b<8;b++){
  int r=0;bool unit=false;
  for(int j=0;j<3;j++)if(b>>j&1){r+=c[j];unit|=c[j]!=0;}
  if(unit)seen|=1<<(r%3);
 }
 return seen==7;
}
struct S{int i,a,d,j,E,idx;Mask two;};
struct Range{int i,a,d,L,U1,E,idx;};
vector<Range> geom(const Box& box,int maxa,int maxi,int depth){
 vector<Range> out;
 for(int i=0,E=1;i<=maxi;i++,E*=2)for(int a=0,d=1;a<=maxa;a++,d*=3){
  if(d>2*E||d*256<E)continue;
  const double sc=(double)d/E,nuL=(double)box.nl/G,nuH=(double)box.nh/G,rL=(double)box.rl/G,rH=(double)box.rh/G;
  const I den=6*cub(I(G)*E),bc=cub(I(G)*d),epsilon=den/1000000000000LL+1,unit=den/G;
  for(size_t idx=0;idx<forms.size();idx++){const Form &f=forms[idx];
   if(a>depth||!f.nonempty3[depth-a])continue;
   const double C=sc*sc*sc*f.A/3,W=sc*sc*sc*f.cap/f.den;if(C>nuL+1e-10)continue;
   const int L=max(-E,(int)ceil((cbrt(6*max(0.,nuH-C-W))-rL)*E/2-1e-7)),
             U1=min(2*E,(int)floor((cbrt(6*max(0.,nuL-C))-rH)*E/2+1e-7));
   const I base=2*f.A*bc, cap=6*f.cap*bc/f.den,inner=6*bc;
   auto low=[&](int j){const I x=I(box.rl)*E+I(2)*j*G;return x>=0 &&
       cub(x)+base+cap-epsilon>=I(box.nh)*unit;};
   auto high=[&](int j){const I x=I(box.rl)*E+I(2)*j*G,y=I(box.rh)*E+I(2)*j*G;
       return y<=I(4)*E*G && cub(y)+base<=I(box.nl)*unit &&
       (!f.cond || cub(x)+base+inner-epsilon<I(box.nh)*unit);};
   int lo=L,hi=U1;while(lo<=hi&&!low(lo))++lo;
   while(lo<=hi&&!high(hi))--hi;
   if(lo<=hi)out.push_back({i,a,d,lo,hi,E,(int)idx});
  }
 }
 return out;
}
struct Phase {int k,r,R;Mask w;};
// F(j) is identically 0 mod 3, with formal derivative 1 mod 3.
// Each initial residue j mod 3 therefore lifts uniquely to a root mod 3^t.
// At full depth the row correction d*B shifts each root by -d*B mod 3d.
struct Tester{
 const vector<Range>&s;int maxb;
 size_t branches=0;Phase blocker{};int bd=0;bool seven=false;
 Tester(const vector<Range>& s,int d,bool seven=false):s(s),maxb(d),seven(seven){}
 struct RootCache {
   const Phase& P; int m,period;
   const vector<int>& powers;
   int depth[21]={};
   array<int,3> roots[21];
   int r2;
   static const vector<int>& powers_at(int b){
      static const auto tab=[](){
         array<vector<int>,12> t;
         for(int b=0,m=3;b<=11;++b,m*=3){
            auto &u=t[b];u.resize(2*m/3);u[0]=1;
            for(size_t j=1;j<u.size();++j){int x=2*u[j-1];u[j]=x>=m?x-m:x;}
         }
         return t;
      }();
      return tab[b];
   }
   RootCache(const Phase& P,int m,int b):P(P),m(m),period(2*m/3),powers(powers_at(b)),
      r2(mod64(int64_t(3)*P.r*P.r-1,m)){}
   int getp(int i){return powers[(P.k-i)%period];}
   int getp2(int i){return powers[(2*(P.k-i))%period];}
   int F(int i,int E,int j){
      const int z=mod64(j,m),z2=int64_t(z)*z%m,z3=int64_t(z)*z2%m;
      const int64_t v=getp(i),v2=getp2(i);
      return mod64(int64_t(3)*E*P.R-int64_t(z)*r2-6*v*z2*P.r-4*v2*z3,m);
   }
   array<int,3> get(int i,int E,int q) {
      // Rows and scales are traversed in increasing a, except when the same
      // cache is reused for different tests. Reset if a shallower root is needed.
      int &d=depth[i]; auto &r=roots[i];
      if(d<3 || d>q){d=3;r={0,1,2};}
      while(d<q){
         for(int &j:r){const int v=F(i,E,j)%(3*d);assert(v%d==0);
             j+=d*((3-v/d)%3);}
         d*=3;
      }
      return r;
   }
 };
 template<typename Filter,typename Visit>
 bool each(RootCache &cache,int b,bool partial,Filter filter,Visit visit){
   for(const auto&o:s){
      if((!partial&&o.a>b)||!filter(o))continue;
      int q=min(3*o.d,cache.m);
      auto check=[&](int j){
         const Mask &t=masktab[o.i][o.a][o.idx][j&63];
         return nonempty(t)&&visit(o,j,t);
      };
      if(q==3){ // no integrality restriction yet
         int hi=partial?min(o.U1,o.L+63):o.U1;
         for(int j=o.L;j<=hi;++j)if(check(j))return true;
      }else{
         auto roots=cache.get(o.i,o.E,q);
         const int delta=(o.a<=b)?o.d*(forms[o.idx].B%3):0;
         for(int j:roots){
            const int a=o.L+mod64(int64_t(j)-delta-o.L,q);
            // The pruning pass uses only this residue class and the binary mask.
            // Every 64 successive lifts repeat those masks exactly.
            const int hi=partial?min(o.U1,a+63*q):o.U1;
            for(int t=a;t<=hi;t+=q)if(check(t))return true;
         }
      }
   }
   return false;
 }
 int quotient(RootCache& cache,const Range&o,int j) {
    const int64_t d=o.d;
    const auto&f=forms[o.idx];
    const int d3=(d*d*d)%cache.m;
    const int u=mod64(cache.F(o.i,o.E,j)-int64_t(f.A)*d3*cache.getp2(o.i)+d*f.B,cache.m);
    assert(u%(3*o.d)==0);
    return u/(3*o.d);
 }
 Mask reduce5(RootCache &cache,const Phase &L,int b,const Mask &need,bool deep){
   const int P=power(3,b),m=3*P; 
   array<array<Mask,25>,2> done;
   for(auto &a:done)for(auto &u:a)u=need;
   vector<S> elig;
   each(cache,b,false,[&](const Range&o){return !forms[o.idx].five.empty()&& forms[o.idx].nonempty3[b-o.a];},
      [&](const Range &range,int j,const Mask&t){
    S o={range.i,range.a,range.d,j,range.E,range.idx,t};
    const auto &f=forms[o.idx];
    if(!((need[0]&t[0])|(need[1]&t[1])|(need[2]&t[2])|(need[3]&t[3])))return false;
    if(!f.all3[b-o.a]&&!f.odd[b-o.a][quotient(cache,range,j)])return false;
    elig.push_back(o);
    const auto &bits=mask5tab[o.idx][o.i&3][o.a&3][mod64(o.j,5)];
    for(int dh=0;dh<2;++dh){
     uint32_t good=bits[(L.k+2*dh)&3];
     while(good){
      const int pos=__builtin_ctz(good);
      for(int z=0;z<4;z++)done[dh][pos][z]&=~o.two[z];
      good&=good-1;
     }
    }
   return false;});
   if(elig.empty())return need;
   Mask w={};
   if(!deep){for(const auto&A:done)for(const auto&W:A)for(int z=0;z<4;z++)w[z]|=W[z];return w;}
   for(int dh=0;dh<2;dh++)for(int r0=0;r0<5;r0++)for(int R0=0;R0<5;R0++){
    const auto &base=done[dh][5*r0+R0];if(!nonempty(base))continue;
    for(int dk=0;dk<5;dk++){
     int k=L.k+2*P*(dh+2*dk);
     array<Mask,25> deeper;for(auto &a:deeper)a=base;
     for(const S&o:elig){const auto&f=forms[o.idx];
      if(!((base[0]&o.two[0])|(base[1]&o.two[1])|(base[2]&o.two[2])|(base[3]&o.two[3])))continue;
      int inv=0;while(inv*3*o.d%25!=1)++inv;
      int p5=powm(2,k-o.i,25),j5=mod(o.j,25);
      for(int dr=0;dr<5;dr++)for(int dR=0;dR<5;dR++){
       int r=r0+5*dr,R=R0+5*dR;
       int t=mod(I(inv)*(I(3)*o.E*R-j5*(3*r*r-1)-6*p5*j5*j5*r-4*p5*p5*j5*j5*j5-I(o.d)*(I(f.A)*o.d*o.d*p5*p5-f.B)),25);
       if(f.five25[t])for(int z=0;z<4;z++)deeper[dr*5+dR][z]&=~o.two[z];
      }
     }
     for(const auto&W:deeper)for(int z=0;z<4;z++)w[z]|=W[z];
     if(w==need)return w;
    }
   }
   return w;
 }
 Mask reduce7(RootCache &cache,const Phase& L,int b,const Mask &need){
   array<Mask,49> done;for(auto &u:done)u=need;
   each(cache,b,false,[&](const Range&o){const auto&f=forms[o.idx];return !f.seven.empty()&&f.nonempty3[b-o.a];},
      [&](const Range &o,int j,const Mask&t){
        const auto&f=forms[o.idx];
        if(!((need[0]&t[0])|(need[1]&t[1])|(need[2]&t[2])|(need[3]&t[3])))return false;
        if(!f.all3[b-o.a]&&!f.odd[b-o.a][quotient(cache,o,j)])return false;
        U good=mask7tab[o.idx][o.i%3][o.a%6][mod64(j,7)][L.k%3];
        while(good){
           const int pos=__builtin_ctzll(good);
           for(int z=0;z<4;z++)done[pos][z]&=~t[z];
           good&=good-1;
        }
        return false;
      });
   Mask w={};for(const auto&t:done)for(int z=0;z<4;z++)w[z]|=t[z];
   return w;
 }
 bool rec(Phase L,int b){
  ++branches;const int m=power(3,b+1);RootCache cache(L,m,b);auto w=L.w;
  if(each(cache,b,false,[&](const Range&o){const auto&f=forms[o.idx];return f.five.empty()&&f.seven.empty()&&f.nonempty3[b-o.a];},
      [&](const Range&o,int j,const Mask&t){
        if(!((w[0]&t[0])|(w[1]&t[1])|(w[2]&t[2])|(w[3]&t[3])))return false;
        const auto &f=forms[o.idx];
        if(!f.all3[b-o.a]&&!f.odd[b-o.a][quotient(cache,o,j)])return false;
        for(int z=0;z<4;z++)w[z]&=~t[z];
        return !nonempty(w);
      }))return true;
  if(b<maxb){
    Mask missing=w;
    if(!each(cache,b,true,[](const Range&){return true;},[&](const Range&,int,const Mask&t){
       for(int z=0;z<4;z++)missing[z]&=~t[z];
       return !nonempty(missing);
    })){blocker=L;bd=b;return false;}
  }
  if(b>=3){w=reduce5(cache,L,b,w,b==maxb&&maxb>=7);if(!nonempty(w))return true;}
  if(seven&&b>=1){w=reduce7(cache,L,b,w);if(!nonempty(w))return true;}
  if(b==maxb){L.w=w;blocker=L;bd=b;return false;}
  int p=m/3;
  for(int dk=0;dk<3;dk++)for(int dr=0;dr<3;dr++)for(int dR=0;dR<3;dR++)
   if(!rec({L.k+2*p*dk,L.r+p*dr,L.R+p*dR,w},b+1))return false;
  return true;
 }
 bool all(){for(int k=30;k<32;k++)if(!rec({k,0,0,ALL},0))return false;return true;}
};
int main(int argc,char**argv){
 const string mode = argc>=5 ? argv[4] : "";
 const bool deep = mode=="deep", deeper = mode=="deeper", seven = mode=="seven"||mode=="seven-wide", wide = mode=="seven-wide";
 const int maxa = deeper?10:deep?9:8, maxb = maxa+1;
 const int ratio = argc>=6 ? atoi(argv[5]) : 4;
 if(ratio<1||ratio>32)throw runtime_error("invalid split ratio");
 for(auto &c:raw){
  Form f;f.id=c[0];f.a=c[1];f.b=c[2];f.c=c[3];f.A=f.a*f.a*f.a+f.b*f.b*f.b+f.c*f.c*f.c;f.B=f.a+f.b+f.c;f.cap=f.a*f.a*f.a;
  if(f.a%7==0||f.b%7==0||f.c%7==0){if(!seven)continue;f.seven=local(f,7,7);}
  f.two=local(f,2,64);if(f.a%5==0||f.b%5==0||f.c%5==0){f.five=local(f,5,5);f.five25=local(f,5,25);}for(int b=0;b<=maxb;b++)f.odd[b]=local(f,3,power(3,b));forms.push_back(move(f));
 }

 size_t oldSize=forms.size();
 for(size_t t=0;t<oldSize;t++){
  const auto &f=forms[t];
  if(f.id!=1&&f.id!=5&&f.id!=33&&f.id!=6)continue;
  Form f1=f;
  f1.cap=wide&&f.id==6 ? 3 : 6;f1.den=wide&&f.id==6 ? 2 : 5;f1.cond=1;
  for(auto &v:f1.odd)for(size_t m=0;m<v.size();m++)if(v.size()==1||m%3==1)v[m]=0;
  forms.push_back(move(f1));
  if(forms[t].id==6){
   Form f2=forms[t];f2.cap=2;f2.cond=2;
   for(auto &v:f2.odd)for(size_t m=0;m<v.size();m++)if(v.size()==1||m%3!=2)v[m]=0;
   forms.push_back(move(f2));
  }
 }
 if(mode=="old")forms.resize(oldSize);
 for(auto&f:forms){
  if(!f.cond&&universal3(f))for(auto&v:f.odd)fill(v.begin(),v.end(),1);
  for(unsigned b=0;b<f.odd.size();b++){
   f.nonempty3[b]=any_of(f.odd[b].begin(),f.odd[b].end(),[](auto u){return u!=0;});
   f.all3[b]=f.nonempty3[b]&&all_of(f.odd[b].begin(),f.odd[b].end(),[](auto u){return u!=0;});
  }
 }
 init_mask(maxa);
 init_mask5();
 if(seven)init_mask7();
 int budget=argc>1?atoi(argv[1]):200000;
 int sec=argc>2?atoi(argv[2]):120;
 if(argc<4)throw runtime_error("need complement boxes");
 ifstream in(argv[3]);if(!in)throw runtime_error("cannot open box list");
 
 auto areaof=[](Box b){return uint64_t(b.rh-b.rl)*(b.nh-b.nl);};
 auto cmp=[&](Box a,Box b){return make_tuple(areaof(a),a.rl,a.nl,a.rh,a.nh)<make_tuple(areaof(b),b.rl,b.nl,b.rh,b.nh);};
 priority_queue<Box,vector<Box>,decltype(cmp)> Q(cmp);
 uint64_t area=0,allarea=0;
 Box tmp;while(in>>tmp.rl>>tmp.rh>>tmp.nl>>tmp.nh){Q.push(tmp);allarea+=areaof(tmp);}
 
 
 int closed=0,steps=0,open=0;auto start=chrono::steady_clock::now();
 vector<Box> unresolved;
 while(!Q.empty()&&steps<budget){
  auto b=Q.top();Q.pop();steps++;
  bool small=(b.rh-b.rl<=16&&b.nh-b.nl<=32),
       terminal=b.rh-b.rl<=1&&b.nh-b.nl<=1;
  int depth=terminal?9:small?8:(b.rh-b.rl<=48&&b.nh-b.nl<=256)?7:6;
  if(deep||deeper)depth=min(maxb,depth+1+(deeper&&small));
  auto shots=geom(b,min(depth,maxa),depth>=7?20:17,depth);
  bool ok=false;Phase blocking{};int bd=0;
  if(!shots.empty()){Tester checker(shots,depth,seven);ok=checker.all();blocking=checker.blocker;bd=checker.bd;}
  if(ok){closed++;area+=(uint64_t)(b.rh-b.rl)*(b.nh-b.nl);cout<<"C "<<b.rl<<" "<<b.rh<<" "<<b.nl<<" "<<b.nh<<" "<<G<<"\n";}
  else if(terminal){
   open++;unresolved.push_back(b);
   if(open<=12){cerr<<"UNRES "<<b.rl<<" "<<b.rh<<" "<<b.nl<<" "<<b.nh<<" phase "<<blocking.k<<" "<<blocking.r<<" "<<blocking.R<<" "<<bd<<"\n";}
  }
  else if((ratio*(b.rh-b.rl)>=b.nh-b.nl&&b.rh-b.rl>1)||b.nh-b.nl<=1){int m=(b.rl+b.rh)/2;Q.push({b.rl,m,b.nl,b.nh});Q.push({m,b.rh,b.nl,b.nh});}
  else {int m=(b.nl+b.nh)/2;Q.push({b.rl,b.rh,b.nl,m});Q.push({b.rl,b.rh,m,b.nh});}
  if(steps%500==0){cerr<<"UPDATE "<<steps<<" "<<closed<<" "<<area<<" "<<allarea<<" "<<Q.size()<<" "<<open<<"\n";cout.flush();}
  if(chrono::steady_clock::now()-start>=chrono::seconds(sec))break;
 }
 cout<<"SUMMARY "<<steps<<" "<<closed<<" "<<area<<" "<<allarea<<" "<<Q.size()<<" "<<open<<"\n";
 while(!Q.empty()){auto b=Q.top();Q.pop();cout<<"P "<<b.rl<<" "<<b.rh<<" "<<b.nl<<" "<<b.nh<<"\n";}
 for(auto&b:unresolved)cout<<"P "<<b.rl<<" "<<b.rh<<" "<<b.nl<<" "<<b.nh<<"\n";
 return 0;
}

