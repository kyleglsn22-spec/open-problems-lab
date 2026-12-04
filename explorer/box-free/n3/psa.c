// plane-level annealing: six permuted copies of PG(2,4) minus a flag on a 20x20 grid.
// maximise #cells in G1&G2&G3 or G4&G5&G6, subject to every cell in some G_i.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
static unsigned long long s[2];
static inline unsigned long long rnd(){unsigned long long a=s[0],b=s[1];s[0]=b;a^=a<<23;s[1]=a^b^(a>>17)^(b>>26);return s[1]+b;}
static inline double ru(){return (rnd()>>11)*(1.0/9007199254740992.0);}
unsigned char B[20][20],g[6][20][20];int m1[20][20],m0[20][20];
int nconst,nunc;double lam;
static inline int isc(int r,int c){return m1[r][c]==3||m0[r][c]==3;}
static inline int isu(int r,int c){return m1[r][c]+m0[r][c]==0;}
static inline void flip(int i,int r,int c){ // toggle g[i][r][c]
  nconst-=isc(r,c);nunc-=isu(r,c);
  int v=g[i][r][c]^=1; if(i<3)m1[r][c]+=v?1:-1;else m0[r][c]+=v?1:-1;
  nconst+=isc(r,c);nunc+=isu(r,c);}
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
  for(int i=0;i<6;i++){int pr[20],pc[20];for(int k=0;k<20;k++)pr[k]=pc[k]=k;
    for(int k=19;k>0;k--){int j=rnd()%(k+1),t=pr[k];pr[k]=pr[j];pr[j]=t;j=rnd()%(k+1);t=pc[k];pc[k]=pc[j];pc[j]=t;}
    for(int r=0;r<20;r++)for(int c=0;c<20;c++)g[i][r][c]=B[pr[r]][pc[c]];}
  for(int r=0;r<20;r++)for(int c=0;c<20;c++){for(int i=0;i<3;i++)m1[r][c]+=g[i][r][c];for(int i=3;i<6;i++)m0[r][c]+=g[i][r][c];}
  for(int r=0;r<20;r++)for(int c=0;c<20;c++){nconst+=isc(r,c);nunc+=isu(r,c);}
  int best=-1;double E=-nconst+lam*nunc;
  for(long it=0;it<iters;it++){
    double T=T0*pow(T1/T0,(double)it/iters);
    int i=rnd()%6,isrow=rnd()&1,a=rnd()%20,b=rnd()%19;if(b>=a)b++;
    swp(i,isrow,a,b);double E2=-nconst+lam*nunc;
    if(E2<=E||ru()<exp((E-E2)/T)){E=E2;
      if(nunc==0&&nconst>best){best=nconst;
        if(best>=70){printf("seed %d it %ld N=%d\n",seed,it,best);fflush(stdout);}
        if(best>=81){FILE*f=fopen("hit.txt","a");fprintf(f,"N=%d seed=%d\n",best,seed);for(int q=0;q<6;q++){for(int r=0;r<20;r++){for(int c=0;c<20;c++)fputc('0'+g[q][r][c],f);fputc('\n',f);}fputc('\n',f);}fclose(f);}
      }
    } else swp(i,isrow,a,b);
    if((it&((1L<<26)-1))==0)fprintf(stderr,"seed %d it %ld T %.3f N %d unc %d best %d\n",seed,it,T,nconst,nunc,best);
  }
  printf("seed %d final best N=%d (cur N=%d unc=%d)\n",seed,best,nconst,nunc);
}
