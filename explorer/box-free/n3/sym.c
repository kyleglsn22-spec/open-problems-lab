// colour-swap ansatz: colour-0 planes = image of colour-1 planes under iota:(r,c)->(r+10,c+10) mod 20.
// maximise n3=#cells in all three planes, subject to: for every cell x, x or iota(x) is covered. Then N = 2*n3.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
static unsigned long long s[2];
static inline unsigned long long rnd(){unsigned long long a=s[0],b=s[1];s[0]=b;a^=a<<23;s[1]=a^b^(a>>17)^(b>>26);return s[1]+b;}
static inline double ru(){return (rnd()>>11)*(1.0/9007199254740992.0);}
unsigned char B[20][20],g[3][20][20];int m[20][20];
int n3,unc;double lam;
static inline int pu(int r,int c){return m[r][c]==0&&m[(r+10)%20][(c+10)%20]==0;}
static inline void flip(int i,int r,int c){
  n3-=m[r][c]==3;unc-=pu(r,c);int v=g[i][r][c]^=1;m[r][c]+=v?1:-1;n3+=m[r][c]==3;unc+=pu(r,c);}
void swp(int i,int isrow,int a,int b){
  for(int k=0;k<20;k++){
    if(isrow){ if(g[i][a][k]!=g[i][b][k]){flip(i,a,k);flip(i,b,k);} }
    else { if(g[i][k][a]!=g[i][k][b]){flip(i,k,a);flip(i,k,b);} }
  }}
int main(int argc,char**argv){
  int seed=atoi(argv[1]);long iters=atol(argv[2]);double T0=atof(argv[3]),T1=atof(argv[4]);lam=atof(argv[5]);
  s[0]=seed*0x9E3779B97F4A7C15ULL+1;s[1]=seed*0xBF58476D1CE4E5B9ULL+7;for(int i=0;i<20;i++)rnd();
  int D[5]={0,1,4,14,16};
  for(int l=1;l<21;l++)for(int p=1;p<21;p++){int d=(p-l+21)%21,in=0;for(int k=0;k<5;k++)if(D[k]==d)in=1;B[l-1][p-1]=in;}
  for(int i=0;i<3;i++){int pr[20],pc[20];for(int k=0;k<20;k++)pr[k]=pc[k]=k;
    for(int k=19;k>0;k--){int j=rnd()%(k+1),t=pr[k];pr[k]=pr[j];pr[j]=t;j=rnd()%(k+1);t=pc[k];pc[k]=pc[j];pc[j]=t;}
    for(int r=0;r<20;r++)for(int c=0;c<20;c++)g[i][r][c]=B[pr[r]][pc[c]];}
  for(int r=0;r<20;r++)for(int c=0;c<20;c++){for(int i=0;i<3;i++)m[r][c]+=g[i][r][c];}
  for(int r=0;r<20;r++)for(int c=0;c<20;c++){n3+=m[r][c]==3;}
  for(int r=0;r<10;r++)for(int c=0;c<20;c++)unc+=pu(r,c);
  int best=-1;double E=-n3+lam*unc;
  for(long it=0;it<iters;it++){
    double T=T0*pow(T1/T0,(double)it/iters);
    int i=rnd()%3,isrow=rnd()&1,a=rnd()%20,b=rnd()%19;if(b>=a)b++;
    swp(i,isrow,a,b);double E2=-n3+lam*unc;
    if(E2<=E||ru()<exp((E-E2)/T)){E=E2;
      if(unc==0&&n3>best){best=n3;
        if(best>=30){printf("seed %d it %ld N=%d\n",seed,it,2*best);fflush(stdout);}
        if(best>=40){char fn[64];sprintf(fn,"sym_%d_%d.txt",2*best,seed);FILE*f=fopen(fn,"w");for(int q=0;q<3;q++){for(int r=0;r<20;r++){for(int c=0;c<20;c++)fputc('0'+g[q][r][c],f);fputc('\n',f);}fputc('\n',f);}fclose(f);}
      }
    } else swp(i,isrow,a,b);
  }
  printf("seed %d final best N=%d (cur n3=%d unc=%d)\n",seed,2*best,n3,unc);
}
