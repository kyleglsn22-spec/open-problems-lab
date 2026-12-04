// best fourth slice for a fixed box-free 20x20x3 stack: maximise S4 = sum of the 12 slot sizes, new 6 slots C4-free.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
static unsigned long long s[2];
static inline unsigned long long rnd(){unsigned long long a=s[0],b=s[1];s[0]=b;a^=a<<23;s[1]=a^b^(a>>17)^(b>>26);return s[1]+b;}
static inline double ru(){return (rnd()>>11)*(1.0/9007199254740992.0);}
int A[3][20][20],x[20][20];int cnt[6][20][20];long viol=0;int size=0;
// slot index 2*z+g : cells with A[z]==g and x==g
static inline void tog(int sl,int r,int c,int on){ // cell (r,c) enters/leaves slot sl
  int z=sl/2,g=sl&1;
  for(int r2=0;r2<20;r2++){ if(r2==r)continue; if(A[z][r2][c]==g&&x[r2][c]==g){
      int a=r<r2?r:r2,b=r<r2?r2:r; if(on){viol+=cnt[sl][a][b];cnt[sl][a][b]++;} else {cnt[sl][a][b]--;viol-=cnt[sl][a][b];} } }
  size+=on?1:-1; }
void flip(int r,int c){int v=x[r][c];
  for(int z=0;z<3;z++) if(A[z][r][c]==v) tog(2*z+v,r,c,0);
  x[r][c]=1-v; v=1-v;
  for(int z=0;z<3;z++) if(A[z][r][c]==v) tog(2*z+v,r,c,1);}
int main(int argc,char**argv){
  int seed=atoi(argv[2]);long iters=atol(argv[3]);double T0=atof(argv[4]),T1=atof(argv[5]),lam=atof(argv[6]);
  s[0]=seed*0x9E3779B97F4A7C15ULL+1;s[1]=seed*0xBF58476D1CE4E5B9ULL+7;for(int i=0;i<20;i++)rnd();
  FILE*f=fopen(argv[1],"r");char buf[64];int n=0;while(fscanf(f,"%63s",buf)==1){for(int c=0;c<20;c++)A[n/20][n%20][c]=buf[c]-'0';n++;if(n==60)break;}fclose(f);
  for(int r=0;r<20;r++)for(int c=0;c<20;c++)x[r][c]=-1;
  // start empty: set x=2 (in no slot), then turn on cells
  for(int r=0;r<20;r++)for(int c=0;c<20;c++){x[r][c]=rnd()&1;}
  for(int sl=0;sl<6;sl++){int z=sl/2,g=sl&1;for(int a=0;a<20;a++)for(int b=a+1;b<20;b++){int k=0;for(int c=0;c<20;c++)k+=(A[z][a][c]==g&&x[a][c]==g&&A[z][b][c]==g&&x[b][c]==g);cnt[sl][a][b]=k;viol+=k*(k-1)/2;}
    for(int r=0;r<20;r++)for(int c=0;c<20;c++)size+=(A[z][r][c]==g&&x[r][c]==g);}
  int best=-1;double E=-size+lam*viol;
  for(long it=0;it<iters;it++){double T=T0*pow(T1/T0,(double)it/iters);
    int r=rnd()%20,c=rnd()%20;flip(r,c);double E2=-size+lam*viol;
    if(E2<=E||ru()<exp((E-E2)/T)){E=E2;if(viol==0&&size>best){best=size;}} else flip(r,c);}
  printf("seed %d best new-slot total %d (cur size %d viol %ld)\n",seed,best,size,viol);
}
