
#include <bits/stdc++.h>
using namespace std;using U=uint64_t;using I=__int128_t;
constexpr int G=32768, K0=30;
int mod64(int64_t a,int m){int z=a%m;return z<0?z+m:z;}
int mod(I a,int m){int z=a%m;return z<0?z+m:z;}
int power(int p,int a){int r=1;while(a--)r*=p;return r;}
int powm(int a,int k,int m){long long r=1;for(;k;k>>=1){if(k&1)r=r*a%m;a=(long long)a*a%m;}return r;}
I cub(I a){return a*a*a;}
using Mask=array<U,4>;
constexpr Mask ALL={~U(0),~U(0),~U(0),~U(0)};
static bool nonempty(Mask a){return a[0]|a[1]|a[2]|a[3];}
struct Box{int rl,rh,nl,nh;};
struct Form{int id,a,b,c,A,B,cap,den=1,cond=0;array<vector<uint8_t>,10> odd;array<bool,10> nonempty3{};vector<uint8_t> two,five,five25;};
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
{608,3,40,120}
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
static Mask masktab[21][9][100][64];
void init_mask(){
 for(int i=0,E=1;i<=20;i++,E*=2)for(int a=0,d=1;a<=8;a++,d*=3){
  int inv=0;while(inv*3*d%64!=1)++inv;
  for(size_t idx=0;idx<forms.size();idx++)for(int j=0;j<64;j++){
   auto &M=masktab[i][a][idx][j];const auto&f=forms[idx];
   int q=0;for(int z:{0,4,16,36}){for(int r=0;r<64;r++){int m=((3*(E%64)*r-j*(3*z-1)+d*f.B)*inv)&63;if(f.two[m])M[q]|=U(1)<<r;}q++;}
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
vector<S> geom(const Box& box,int maxa,int maxi,int depth){
 vector<S> out;
 for(int i=0,E=1;i<=maxi;i++,E*=2)for(int a=0,d=1;a<=maxa;a++,d*=3){
  if(d>2*E||d*256<E)continue;
  const double sc=(double)d/E,nuL=(double)box.nl/G,nuH=(double)box.nh/G,rL=(double)box.rl/G,rH=(double)box.rh/G;
  int inv=0;while(inv*3*d%64!=1)++inv;
  const I den=6*cub(I(G)*E),bc=cub(I(G)*d),epsilon=den/1000000000000LL+1;
  for(size_t idx=0;idx<forms.size();idx++){const Form &f=forms[idx];
   if(a>depth||!f.nonempty3[depth-a])continue;
   const double C=sc*sc*sc*f.A/3,W=sc*sc*sc*f.cap/f.den;if(C>nuL+1e-10)continue;
   const int L=max(-E,(int)ceil((cbrt(6*max(0.,nuH-C-W))-rL)*E/2-1e-7)),
             U1=min(2*E,(int)floor((cbrt(6*max(0.,nuL-C))-rH)*E/2+1e-7));
   const I base=2*f.A*bc, cap=6*f.cap*bc/f.den,inner=6*bc;
   for(int j=L;j<=U1;j++){
    const I x=I(box.rl)*E+I(2)*j*G,y=I(box.rh)*E+I(2)*j*G;
    if(x<0||y>I(4)*E*G)continue;
    if((cub(y)+base)*G>I(box.nl)*den||(cub(x)+base+cap-epsilon)*G<I(box.nh)*den)continue;
    if(f.cond && (cub(x)+base+inner-epsilon)*G>=I(box.nh)*den)continue;
    const Mask &M=masktab[i][a][idx][j&63];
    if(nonempty(M))out.push_back({i,a,d,j,E,(int)idx,M});
   }
  }
 }
 return out;
}
struct Phase {int k,r,R;Mask w;};
struct PShot {int A,B,C,R,D,F,j;Mask w;};
struct Tester{
 const vector<S>&s;int maxb;array<map<int,vector<PShot>>,10> memo;
 size_t branches=0;Phase blocker{};int bd=0;
 Tester(const vector<S>&s,int d):s(s),maxb(d){}
 const vector<PShot>& phase(int k,int b){
  auto it=memo[b].find(k);if(it!=memo[b].end())return it->second;
  const int m=power(3,b+1);vector<PShot> z;
  for(const S &o:s){
   if(o.a>b)continue;const Form &f=forms[o.idx];if(!f.five.empty())continue;const int q=3*o.d,bs=b-o.a;const auto &v=f.odd[bs];
   if(!f.nonempty3[bs])continue;
   int p=powm(2,k-o.i,m),j=mod(o.j,m);
   int p2=mod(I(p)*p,m),j2=mod(I(j)*j,m),j3=mod(I(j2)*j,m);
   int dummy=mod(I(f.A)*o.d*o.d*p2-f.B,m);
   int C=mod(j-I(4)*p2*j3-I(o.d)*dummy,m),L=mod(-I(6)*p*j2,m),H=mod(-I(3)*j,m);
   z.push_back({mod(I(3)*o.E,m),H,C,L,q,o.idx,bs,o.two});
  }
  return memo[b].emplace(k,move(z)).first->second;
 }

 Mask reduce5(const Phase &L,int b,const Mask &need,bool deep){
   const int P=power(3,b),m=3*P; 
   array<array<Mask,25>,2> done;
   for(auto &a:done)for(auto &u:a)u=need;
   vector<const S*> elig;
   for(const auto&o:s){
    if(o.a>b)continue;
    const auto &f=forms[o.idx];if(f.five.empty())continue;
    if(!((need[0]&o.two[0])|(need[1]&o.two[1])|(need[2]&o.two[2])|(need[3]&o.two[3])))continue;
    int p=powm(2,L.k-o.i,m),j=mod(o.j,m),r=L.r;
    int u=mod(I(3)*o.E*L.R-j*(I(3)*r*r-1)-I(6)*p*j*j*r-I(4)*p*p*j*j*j-I(o.d)*(I(f.A)*o.d*o.d*p*p-f.B),m);
    if(u%(3*o.d)||!f.odd[b-o.a][u/(3*o.d)])continue;
    elig.push_back(&o);
    int inv=0;while(inv*3*o.d%5!=1)++inv;
    for(int dh=0;dh<2;dh++){
     int p5=powm(2,L.k+2*P*dh-o.i,5),j5=mod(o.j,5);
     for(int R=0;R<5;R++)for(int r5=0;r5<5;r5++){
      int t=mod(I(inv)*(I(3)*o.E*R-j5*(3*r5*r5-1)-6*p5*j5*j5*r5-4*p5*p5*j5*j5*j5-I(o.d)*(I(f.A)*o.d*o.d*p5*p5-f.B)),5);
      if(f.five[t])for(int z=0;z<4;z++)done[dh][r5*5+R][z]&=~o.two[z];
     }
    }
   }
   if(elig.empty())return need;
   Mask w={};
   if(!deep){for(const auto&A:done)for(const auto&W:A)for(int z=0;z<4;z++)w[z]|=W[z];return w;}
   for(int dh=0;dh<2;dh++)for(int r0=0;r0<5;r0++)for(int R0=0;R0<5;R0++){
    const auto &base=done[dh][5*r0+R0];if(!nonempty(base))continue;
    for(int dk=0;dk<5;dk++){
     int k=L.k+2*P*(dh+2*dk);
     array<Mask,25> deeper;for(auto &a:deeper)a=base;
     for(const auto*sh:elig){const S&o=*sh;const auto&f=forms[o.idx];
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
 bool rec(Phase L,int b){
  branches++;const auto&table=phase(L.k,b);const int m=power(3,b+1);
  auto w=L.w;
  for(const auto&o:table){
   if(!((w[0]&o.w[0])|(w[1]&o.w[1])|(w[2]&o.w[2])|(w[3]&o.w[3])))continue;
   int u=mod64(int64_t(o.A)*L.R+o.C+int64_t(o.R)*L.r+int64_t(o.B)*L.r*L.r,m);
   if(u%o.D||!forms[o.F].odd[o.j][u/o.D])continue;
   for(int z=0;z<4;z++)w[z]&=~o.w[z];
   if(!nonempty(w))return true;
  }
  if(b<maxb){
   Mask keep={};
   array<int,21> powers={};
   for(const auto&o:s){
    if(((w[0]&o.two[0]&~keep[0])|(w[1]&o.two[1]&~keep[1])|(w[2]&o.two[2]&~keep[2])|(w[3]&o.two[3]&~keep[3]))==0)continue;
    int q=min(3*o.d,m);
    if(q>3){
     if(!powers[o.i])powers[o.i]=powm(2,L.k-o.i,m);
     int p=powers[o.i],j=mod64(o.j,q),r=L.r;
     I u=I(3)*o.E*L.R-j*(I(3)*r*r-1)-I(6)*p*j*j*r-I(4)*p*p*j*j*j-I(o.d)*(I(forms[o.idx].A)*o.d*o.d*p*p-forms[o.idx].B);
     if(u%q)continue;
    }
    for(int z=0;z<4;z++)keep[z]|=o.two[z];
   }
   for(int z=0;z<4;z++)if(w[z]&~keep[z]){blocker=L;bd=b;return false;}
  }
  if(b>=3){w=reduce5(L,b,w,b==maxb&&maxb>=7);if(!nonempty(w))return true;}
  if(b==maxb){L.w=w;blocker=L;bd=b;return false;}
  int p=m/3;
  for(int dk=0;dk<3;dk++)for(int dr=0;dr<3;dr++)for(int dR=0;dR<3;dR++)
   if(!rec({L.k+2*p*dk,L.r+p*dr,L.R+p*dR,w},b+1))return false;
  return true;
 }
 bool all(){for(int k=30;k<32;k++)if(!rec({k,0,0,ALL},0))return false;return true;}
};
int main(int argc,char**argv){
 for(auto &c:raw){
  Form f;f.id=c[0];f.a=c[1];f.b=c[2];f.c=c[3];f.A=f.a*f.a*f.a+f.b*f.b*f.b+f.c*f.c*f.c;f.B=f.a+f.b+f.c;f.cap=f.a*f.a*f.a;
  f.two=local(f,2,64);if(f.a%5==0||f.b%5==0||f.c%5==0){f.five=local(f,5,5);f.five25=local(f,5,25);}for(int b=0;b<=9;b++)f.odd[b]=local(f,3,power(3,b));forms.push_back(move(f));
 }

 size_t oldSize=forms.size();
 for(size_t t=0;t<oldSize;t++){
  const auto &f=forms[t];
  if(f.id!=1&&f.id!=5&&f.id!=33&&f.id!=6)continue;
  Form f1=f;
  f1.cap=6;f1.den=5;f1.cond=1;
  for(auto &v:f1.odd)for(size_t m=0;m<v.size();m++)if(v.size()==1||m%3==1)v[m]=0;
  forms.push_back(move(f1));
  if(forms[t].id==6){
   Form f2=forms[t];f2.cap=2;f2.cond=2;
   for(auto &v:f2.odd)for(size_t m=0;m<v.size();m++)if(v.size()==1||m%3!=2)v[m]=0;
   forms.push_back(move(f2));
  }
 }
 if(argc==5 && string(argv[4])=="old")forms.resize(oldSize);
 for(auto&f:forms){
  if(!f.cond&&universal3(f))for(auto&v:f.odd)fill(v.begin(),v.end(),1);
  for(unsigned b=0;b<f.odd.size();b++)f.nonempty3[b]=any_of(f.odd[b].begin(),f.odd[b].end(),[](auto u){return u!=0;});
 }
 init_mask();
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
  auto shots=geom(b,depth>=8?8:depth,depth>=7?20:17,depth);
  bool ok=false;Phase blocking{};int bd=0;
  if(!shots.empty()){Tester checker(shots,depth);ok=checker.all();blocking=checker.blocker;bd=checker.bd;}
  if(ok){closed++;area+=(uint64_t)(b.rh-b.rl)*(b.nh-b.nl);cout<<"C "<<b.rl<<" "<<b.rh<<" "<<b.nl<<" "<<b.nh<<" "<<G<<"\n";}
  else if(terminal){
   open++;unresolved.push_back(b);
   if(open<=12){cerr<<"UNRES "<<b.rl<<" "<<b.rh<<" "<<b.nl<<" "<<b.nh<<" phase "<<blocking.k<<" "<<blocking.r<<" "<<blocking.R<<" "<<bd<<"\n";}
  }
  else if((4*(b.rh-b.rl)>=b.nh-b.nl&&b.rh-b.rl>1)||b.nh-b.nl<=1){int m=(b.rl+b.rh)/2;Q.push({b.rl,m,b.nl,b.nh});Q.push({m,b.rh,b.nl,b.nh});}
  else {int m=(b.nl+b.nh)/2;Q.push({b.rl,b.rh,b.nl,m});Q.push({b.rl,b.rh,m,b.nh});}
  if(steps%500==0){cerr<<"UPDATE "<<steps<<" "<<closed<<" "<<area<<" "<<allarea<<" "<<Q.size()<<" "<<open<<"\n";cout.flush();}
  if(chrono::steady_clock::now()-start>=chrono::seconds(sec))break;
 }
 cout<<"SUMMARY "<<steps<<" "<<closed<<" "<<area<<" "<<allarea<<" "<<Q.size()<<" "<<open<<"\n";
 while(!Q.empty()){auto b=Q.top();Q.pop();cout<<"P "<<b.rl<<" "<<b.rh<<" "<<b.nl<<" "<<b.nh<<"\n";}
 for(auto&b:unresolved)cout<<"P "<<b.rl<<" "<<b.rh<<" "<<b.nl<<" "<<b.nh<<"\n";
}

