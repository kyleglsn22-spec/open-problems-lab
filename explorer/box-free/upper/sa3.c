// SA: 20x20x3 arrays (k x k grid, 3 slices) with no mono box across any 2 slices; maximise N = #cells constant across slices.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
int k=20; unsigned char a[3][24][24];
static unsigned long long rs=88172645463325252ULL;
static inline unsigned long long rnd(){rs^=rs<<13;rs^=rs>>7;rs^=rs<<17;return rs;}
static inline double ur(){return (rnd()>>11)*(1.0/9007199254740992.0);}
int boxes_at(int t,int x,int y){ // mono boxes containing cell (x,y) in slice t, with another slice u
 int c=0; for(int u=0;u<3;u++) if(u!=t){ int v=a[t][x][y]; if(a[u][x][y]!=v) continue;
  for(int x2=0;x2<k;x2++) if(x2!=x && a[t][x2][y]==v && a[u][x2][y]==v)
   for(int y2=0;y2<k;y2++) if(y2!=y && a[t][x][y2]==v && a[u][x][y2]==v && a[t][x2][y2]==v && a[u][x2][y2]==v) c++; }
 return c;}
int isconst(int x,int y){return a[0][x][y]==a[1][x][y]&&a[1][x][y]==a[2][x][y];}
int main(int argc,char**argv){ long it=atol(argv[1]); double lam=atof(argv[2]),T0=atof(argv[3]); rs^=atoll(argv[4])*2654435761ULL;
 for(int t=0;t<3;t++)for(int x=0;x<k;x++)for(int y=0;y<k;y++)a[t][x][y]=rnd()&1;
 long B=0; for(int t=0;t<3;t++)for(int x=0;x<k;x++)for(int y=0;y<k;y++)B+=boxes_at(t,x,y); B/=8; // each box counted 4 cells x 2 slices
 int N=0; for(int x=0;x<k;x++)for(int y=0;y<k;y++)N+=isconst(x,y);
 int bestN=-1;
 for(long i=0;i<it;i++){ double T=T0*(1-(double)i/it)+0.02; int t=rnd()%3,x=rnd()%k,y=rnd()%k;
  int b0=boxes_at(t,x,y), c0=isconst(x,y); a[t][x][y]^=1; int b1=boxes_at(t,x,y), c1=isconst(x,y);
  double dE=lam*(b1-b0)-(c1-c0);
  if(dE<=0||ur()<exp(-dE/T)){B+=b1-b0;N+=c1-c0; if(B==0&&N>bestN){bestN=N;}} else a[t][x][y]^=1; }
 printf("bestN(box-free)=%d final B=%ld N=%d\n",bestN,B,N); return 0;}
