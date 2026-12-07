// Exact local images of (S, T) = (sum z^2 / 2, sum z^3 / 6) over zero-sum 7-tuples.
// 2-adic: z mod 16 with sum == 0 mod 16 -> (S mod 8, T mod 8)   [S needs z mod 8, T needs sum z^3 mod 16 /2 * 3^{-1}]
// 3-adic: z mod 9 with sum == 0 mod 9  -> (S mod 9, T mod 9)    [T needs sum z^3 mod 27 /3 * 2^{-1}]
#include <stdio.h>
int main(){
  int seen2[8][8]={{0}}, seen3[9][9]={{0}};
  int z[7];
  // 2-adic
  for(long code=0; code<(1L<<24); code++){ // 6 free variables mod 16
    long c=code; int s=0; for(int i=0;i<6;i++){ z[i]=c&15; c>>=4; s+=z[i]; }
    z[6]=((-s)%16+16)%16;
    long q=0,cb=0; for(int i=0;i<7;i++){ q+=z[i]*z[i]; cb+=(long)z[i]*z[i]*z[i]; }
    // exact zero-sum lift: replace z6 by z6 - 16k so that sum = 0; residues mod 16 unchanged, and q mod 16, cb mod 16 unchanged
    int S=(int)((q/2)%8); // q even since sum z = 0 mod 2 => sum z^2 even
    // T = cb/6 ; mod 8: cb/2 mod 8 then * 3^{-1} mod 8 (3^{-1} = 3 mod 8)
    int T=(int)(((cb/2)%8)*3%8);
    seen2[S][T]=1;
  }
  // 3-adic
  for(long code=0; code<531441; code++){ long c=code; int s=0; for(int i=0;i<6;i++){ z[i]=c%9; c/=9; s+=z[i]; }
    z[6]=((-s)%9+9)%9;
    long q=0,cb=0; for(int i=0;i<7;i++){ q+=z[i]*z[i]; cb+=(long)z[i]*z[i]*z[i]; }
    int S=(int)((q%18)*5%9); // q/2 mod 9 = q * 2^{-1} = q*5 mod 9
    // T = cb/6 mod 9: cb/3 mod 9 then * 2^{-1}=5
    int T=(int)(((cb/3)%9)*5%9);
    seen3[S][T]=1;
  }
  printf("2-adic missing (S mod 8, T mod 8):"); int m2=0; for(int a=0;a<8;a++)for(int b=0;b<8;b++) if(!seen2[a][b]){printf(" (%d,%d)",a,b);m2++;} printf("  [%d/64]\n",m2);
  printf("3-adic missing (S mod 9, T mod 9):"); int m3=0; for(int a=0;a<9;a++)for(int b=0;b<9;b++) if(!seen3[a][b]){printf(" (%d,%d)",a,b);m3++;} printf("  [%d/81]\n",m3);
  return 0;
}
