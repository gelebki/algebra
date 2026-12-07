// Six-term balanced band checker (regression family).
// Band [6Q(H+1), 6Q(H+2)-1]; centres (h, j) with six offsets |z| <= ceil(2 sqrt h), sum z = j; 3+3 meet in the middle.
// Usage: band6 H  h1 j1  h2 j2 ...   -> prints miss count, then ALL missed targets as absolute n (one per line after the count line)
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
typedef long long ll;
static ll Q(ll x){ return (x*x*x-x)/6; }
typedef struct { ll v; int j; } item;
static int cmp(const void*a,const void*b){ const item*x=a,*y=b; if(x->j!=y->j) return x->j<y->j?-1:1; return x->v<y->v?-1:(x->v>y->v); }
int main(int argc,char**argv){
  ll H=atoll(argv[1]); ll lo=6*Q(H+1), hi=6*Q(H+2)-1, W=hi-lo+1;
  unsigned char*cov=calloc(W,1);
  for(int a=2;a+1<argc;a+=2){
    ll h=atoll(argv[a]); int jt=atoi(argv[a+1]); int r=(int)ceil(2*sqrt((double)h)); int n=2*r+1;
    ll*qz=malloc(sizeof(ll)*n); for(int i=0;i<n;i++) qz[i]=Q(h+i-r);
    ll c=0; item*A=malloc(sizeof(item)*(ll)n*n*n);
    for(int x=0;x<n;x++)for(int y=x;y<n;y++)for(int z=y;z<n;z++){A[c].v=qz[x]+qz[y]+qz[z];A[c].j=x+y+z-3*r;c++;}
    qsort(A,c,sizeof(item),cmp);
    int jmin=-3*r,jmax=3*r; ll*st=malloc(sizeof(ll)*(jmax-jmin+2));
    { ll p=0; for(int jj=jmin;jj<=jmax+1;jj++){ while(p<c&&A[p].j<jj) p++; st[jj-jmin]=p; } }
    for(ll i=0;i<c;i++){ int j2=jt-A[i].j; if(j2<jmin||j2>jmax) continue;
      ll s=st[j2-jmin], e=st[j2-jmin+1]; ll want=lo-A[i].v; ll L=s,R=e;
      while(L<R){ ll M=(L+R)/2; if(A[M].v<want) L=M+1; else R=M; }
      for(ll k=L;k<e;k++){ ll t=A[i].v+A[k].v; if(t>hi) break; cov[t-lo]=1; } }
    free(A);free(qz);free(st);
  }
  ll miss=0; for(ll t=0;t<W;t++) if(!cov[t]) miss++;
  printf("%lld\n",miss); for(ll t=0;t<W;t++) if(!cov[t]) printf("%lld\n",lo+t);
  return 0;
}
