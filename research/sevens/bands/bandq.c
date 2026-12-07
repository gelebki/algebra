// Exact band-coverage checker for sums of seven tetrahedral numbers clustered near centres.
// Q(x) = (x^3 - x)/6. Target band [7Q(H+1), 7Q(H+2) - 1].
// Usage: band H  h1 j1  h2 j2 ...   (centre h with total offset j = sum z_i), |z_i| <= ceil(2 sqrt h)
// Env Q4=q1,q2,...: keep only 3+4 splits whose 4-part offset sum (quartet sum q) is in the list.
// Prints: number of uncovered targets, then up to 50 uncovered targets as offsets from band start.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
typedef long long ll;
static ll Q(ll x){ return (x*x*x - x)/6; }
typedef struct { ll v; int j; } item;
static int cmp(const void*a,const void*b){ const item*x=a,*y=b; if(x->j!=y->j) return x->j<y->j?-1:1; return x->v<y->v?-1:(x->v>y->v); }
int main(int argc,char**argv){
  int qs[64],nq=0; const char*qe=getenv("Q4");
  if(qe){ char buf[512]; strncpy(buf,qe,511); buf[511]=0; for(char*t=strtok(buf,",");t&&nq<64;t=strtok(NULL,",")) qs[nq++]=atoi(t); }
  ll H=atoll(argv[1]); ll lo=7*Q(H+1), hi=7*Q(H+2)-1; ll W=hi-lo+1;
  unsigned char *cov=calloc(W,1);
  for(int a=2;a+1<argc;a+=2){
    ll h=atoll(argv[a]); int jt=atoi(argv[a+1]);
    int r=(int)ceil(2*sqrt((double)h)); int n=2*r+1;
    ll *qz=malloc(sizeof(ll)*n); for(int i=0;i<n;i++) qz[i]=Q(h+i-r);
    // 3-sums (nondecreasing index tuples suffice: order irrelevant)
    ll c3=0,c4=0;
    item *A=malloc(sizeof(item)*(ll)n*n*n), *B=malloc(sizeof(item)*(ll)n*n*n*n);
    for(int x=0;x<n;x++)for(int y=x;y<n;y++)for(int z=y;z<n;z++){A[c3].v=qz[x]+qz[y]+qz[z];A[c3].j=x+y+z-3*r;c3++;}
    for(int x=0;x<n;x++)for(int y=x;y<n;y++)for(int z=y;z<n;z++)for(int w=z;w<n;w++){B[c4].v=qz[x]+qz[y]+qz[z]+qz[w];B[c4].j=x+y+z+w-4*r;c4++;}
    qsort(B,c4,sizeof(item),cmp);
    // index B by j
    int jmin=-4*r,jmax=4*r; ll *st=malloc(sizeof(ll)*(jmax-jmin+2));
    for(int jj=jmin;jj<=jmax+1;jj++) st[jj-jmin]=0;
    { ll p=0; for(int jj=jmin;jj<=jmax+1;jj++){ while(p<c4 && B[p].j<jj) p++; st[jj-jmin]=p; } }
    for(ll i=0;i<c3;i++){
      int j4=jt-A[i].j; if(j4<jmin||j4>jmax) continue;
      if(qe){ int ok=0; for(int u=0;u<nq;u++) if(qs[u]==j4) ok=1; if(!ok) continue; }
      ll s=st[j4-jmin], e=st[j4-jmin+1];
      ll want=lo-A[i].v;
      // binary search first B.v >= want in [s,e)
      ll L=s,R=e; while(L<R){ ll M=(L+R)/2; if(B[M].v<want) L=M+1; else R=M; }
      for(ll k=L;k<e;k++){ ll t=A[i].v+B[k].v; if(t>hi) break; cov[t-lo]=1; }
    }
    free(A);free(B);free(qz);free(st);
  }
  ll miss=0; for(ll t=0;t<W;t++) if(!cov[t]) miss++;
  printf("%lld",miss); int shown=0;
  for(ll t=0;t<W && shown<50;t++) if(!cov[t]){ printf(" %lld",t); shown++; }
  printf("\n"); return 0;
}
