#define main progression_program
#include "progression_sweep.cpp"
#undef main

int main(){
 mt19937 gen(20261208);
 std::uniform_int_distribution<int> small(-900,900);
 // Literal states in 3-adic depth boxes and explicit candidate lift checks,
 // independent of the enumeration used by Tester::each.
 uint64_t checked=0;
 for(int ex=0;ex<3000;++ex){
   const int b=gen()%10, m=power(3,b+1);
   const int i=gen()%21, E=1<<i, a=gen()%9, d=power(3,a), q=min(3*d,m);
   const int lo=small(gen), hi=lo+gen()%257;
   const int aa=1+gen()%48, bb=1+gen()%48, cc=1+gen()%48;
   const int ra=aa*aa*aa+bb*bb*bb+cc*cc*cc, B=aa+bb+cc;
   const int id=(int)forms.size();
   forms.push_back(Form{});forms.back().A=ra;forms.back().B=B;
   // All-ones binary mask makes the enumeration visible.
   for(auto &t:masktab[i][a][id])t=ALL;
   const Phase phase={30+int(gen()%200),int(gen()%(m/3)),int(gen()%(m/3)),ALL};
   const vector<Range> ranges{{i,a,d,lo,hi,E,id}};
   Tester tester(ranges,b);
   Tester::RootCache cache(phase,m,b);
   vector<int> found,expected;
   if(a<=b){ // full depth: enumerate all valid lifts
     tester.each(cache,b,false,[](const Range&){return true;},[&](const Range&o,int j,const Mask&){
       found.push_back(j);const int Q=tester.quotient(cache,o,j);
       const I P=powm(2,phase.k-i,m),r=phase.r,t=j;
       const I N=I(3)*E*phase.R-t*(3*r*r-1)-6*P*t*t*r-4*P*P*t*t*t-I(d)*(I(ra)*d*d*P*P-B);
       if(mod(N,m)!=Q*3*d)abort();
       return false;});
   }else{ // partial depth: up to 64 per progression suffices for binary masks
     tester.each(cache,b,true,[](const Range&){return true;},[&](const Range&,int j,const Mask&){
       found.push_back(j);return false;});
   }
   const I P=powm(2,phase.k-i,m),r=phase.r;
   set<int> foundMask, expectedMask;
   for(I j=lo;j<=hi;++j){
      const I u=I(3)*E*phase.R-j*(3*r*r-1)-6*P*j*j*r-4*P*P*j*j*j-I(d)*(I(ra)*d*d*P*P-B);
      if(u%q==0){expected.push_back(int(j));expectedMask.insert(int(j)&63);}
      checked++;
   }
   sort(found.begin(),found.end());
   for(int j:found)foundMask.insert(j&63);
   if(a<=b ? found!=expected : foundMask!=expectedMask)abort();
   forms.pop_back();
 }
 // The cached mod-5 table must equal literal numerator evaluation for
 // arbitrary scale exponents and signed lifts, not just for small indices.
 for(int i=0;i<5;++i){
   Form f{};f.A=4+gen()%1000;f.B=1+gen()%50;f.five.resize(5);
   for(auto &t:f.five)t=gen()%2;
   forms.push_back(move(f));
 }
 init_mask5();
 for(int x=0;x<1000;++x){
   int i=gen()%21,a=gen()%11,k=30+gen()%100,j=small(gen),idx=gen()%5;
   int E=1<<i,d=power(3,a),p=powm(2,k-i,5),inv=1;
   while(inv*3*d%5!=1)++inv;
   const auto &f=forms[idx];
   uint32_t want=0;
   for(int r=0;r<5;++r)for(int R=0;R<5;++R){
     I t=j;
     const int val=mod(I(inv)*(I(3)*E*R-t*(3*r*r-1)-6*p*t*t*r-4*p*p*t*t*t-I(d)*(I(f.A)*d*d*p*p-f.B)),5);
     if(f.five[val])want|=uint32_t(1)<<(5*r+R);
   }
   if(mask5tab[idx][i&3][a&3][mod64(j,5)][k&3]!=want)abort();
 }
 cout<<"3000 phase/interval comparisons; "<<checked<<" brute lift checks; all exact matches\n";
 cout<<"1000 mod-5 mask comparisons; all exact matches\n";
}
