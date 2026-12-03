// SA from a seed stack: maximise N (constant cells) with zero monochromatic boxes in a KxKx3 stack.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <string.h>
#define K 20
typedef unsigned int u32;
static u32 A[3][K]; static int FR[K],nfr;
static unsigned long long s=88172645463325252ULL;
static inline unsigned long long rnd(){s^=s<<13;s^=s>>7;s^=s<<17;return s;}
static inline double urand(){return (rnd()>>11)*(1.0/9007199254740992.0);}
#define FULL ((1u<<K)-1)
static int boxes_rows(int r){ // boxes involving row r (pairs r, other)
  int b=0;
  for(int p=0;p<3;p++){int s1=p==2?1:0,t1=p==0?1:2;
    u32 e=A[s1][r]&A[t1][r], f=(~A[s1][r])&(~A[t1][r])&FULL;
    for(int j=0;j<K;j++){ if(j==r) continue;
      int k=__builtin_popcount(e&A[s1][j]&A[t1][j]); b+=k*(k-1)/2;
      k=__builtin_popcount(f&~A[s1][j]&~A[t1][j]&FULL); b+=k*(k-1)/2; } }
  return b;}
static int total_boxes(){int b=0;for(int r=0;r<K;r++)b+=boxes_rows(r);return b/2;}
static int constN(){int n=0;for(int r=0;r<K;r++){u32 a=A[0][r]&A[1][r]&A[2][r], z=~(A[0][r]|A[1][r]|A[2][r])&FULL; n+=__builtin_popcount(a)+__builtin_popcount(z);}return n;}
static int rowN(int r){u32 a=A[0][r]&A[1][r]&A[2][r], z=~(A[0][r]|A[1][r]|A[2][r])&FULL; return __builtin_popcount(a)+__builtin_popcount(z);}
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); double T0=atof(argv[2]),T1=atof(argv[3]); long iters=atol(argv[4]); s^=atol(argv[5])*0x9E3779B97F4A7C15ULL; double W=atof(argv[6]);
  char buf[64]; for(int t=0;t<3;t++)for(int r=0;r<K;r++){ if(fscanf(f,"%s",buf)!=1)return 1; A[t][r]=0; for(int c=0;c<K;c++) if(buf[c]=='1')A[t][r]|=1u<<c; }
  for(int a=7;a<argc;a++)FR[nfr++]=atoi(argv[a]); if(!nfr){for(int r=0;r<K;r++)FR[nfr++]=r;} int B=total_boxes(),N=constN(); int best=B==0?N:-1; printf("start boxes %d N %d\n",B,N);fflush(stdout);
  for(long it=0;it<iters;it++){
    double T=T0*pow(T1/T0,(double)it/iters);
    int t=rnd()%3,r=FR[rnd()%nfr],c=rnd()%K; int nm=1+(rnd()%4==0); int t2=rnd()%3,c2=rnd()%K;
    int b0=boxes_rows(r),n0=rowN(r);
    A[t][r]^=1u<<c; if(nm==2)A[t2][r]^=1u<<c2;
    int b1=boxes_rows(r),n1=rowN(r);
    double d=W*(b1-b0)-(n1-n0);
    if(d<=0||urand()<exp(-d/T)){B+=b1-b0;N+=n1-n0; if(B==0&&N>best){best=N;printf("it %ld best N %d\n",it,best);fflush(stdout);
        if(N>=81){char nm2[64];sprintf(nm2,"found_%d_%s_%d.txt",N,argv[5],nfr);FILE*g=fopen(nm2,"w");for(int tt=0;tt<3;tt++){for(int rr=0;rr<K;rr++){for(int cc=0;cc<K;cc++)fputc((A[tt][rr]>>cc&1)?'1':'0',g);fputc('\n',g);}fputc('\n',g);}fclose(g);} } }
    else{A[t][r]^=1u<<c; if(nm==2)A[t2][r]^=1u<<c2;}
  }
  printf("end boxes %d N %d best %d\n",B,N,best); return 0;}
