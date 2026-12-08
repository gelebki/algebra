// For form (1,b,c) and box |x|<=g, |y|<=b g, |z|<=c g: check every M with 0<=M<=cap*g^2 that satisfies
// the local test (here: M represented by the form at all, computed by brute force without box) and the
// mod-3 condition, is represented INSIDE the box.  Reports counterexamples.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int argc,char**argv){
  int b=atoi(argv[1]),c=atoi(argv[2]),num=atoi(argv[3]),den=atoi(argv[4]),cond=atoi(argv[5]),G=atoi(argv[6]);
  long bad=0,tested=0;
  for(int g=1;g<=G;g++){
    long Mmax=(long)num*g*g/den;
    long big=Mmax; char *inbox=calloc(big+1,1),*any=calloc(big+1,1);
    long R=1; while(R*R<=big) R++;
    for(long x=0;x<=R;x++)for(long y=0;b*y*y+x*x<=big;y++)for(long z=0;x*x+b*y*y+c*z*z<=big;z++){
      long M=x*x+b*y*y+c*z*z; any[M]=1; if(x<=g&&y<=(long)b*g&&z<=(long)c*g) inbox[M]=1;}
    for(long M=0;M<=Mmax;M++){
      if(cond==1&&M%3==1)continue; if(cond==2&&M%3!=2)continue;
      if(!any[M])continue; tested++;
      if(!inbox[M]){bad++; if(bad<=5)printf("FAIL form(1,%d,%d) cap %d/%d cond %d: g=%d M=%ld (M/g^2=%.3f)\n",b,c,num,den,cond,g,M,(double)M/g/g);}
    }
    free(inbox);free(any);
  }
  printf("form (1,%d,%d) cap %d/%d cond %d, g<=%d: tested %ld, box failures %ld\n",b,c,num,den,cond,G,tested,bad);
}
