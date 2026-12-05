// adversarial test of the slice inequality  N2 >= 8*(Er+Ec) - 60 - 14*[weight odd]
// over 20x20 0/1 matrices whose column-pair and row-pair codegrees (both colours) all lie in {3,4,5}.
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#define N 20
int M[N][N];
static int pen(int d){ return d>5? d-5 : (d<3? 3-d : 0); }
int eval(int *V,int *sp,int *en,int *w){
  int v=0,s=0,e=0,W=0;
  for(int a=0;a<N;a++) for(int b=0;b<a;b++){
    int c1=0,c0=0,r1=0,r0=0;
    for(int k=0;k<N;k++){ c1+=M[k][a]&M[k][b]; c0+=(1-M[k][a])&(1-M[k][b]); r1+=M[a][k]&M[b][k]; r0+=(1-M[a][k])&(1-M[b][k]); }
    v+=pen(c1)+pen(c0)+pen(r1)+pen(r0); s+=(c1==3)+(c0==3)+(r1==3)+(r0==3);
  }
  for(int a=0;a<N;a++){ int c=0,r=0; for(int k=0;k<N;k++){c+=M[k][a]; r+=M[a][k];} e+=(c-10)*(c-10)+(r-10)*(r-10); W+=c; }
  *V=v;*sp=s;*en=e;*w=W; return 0;
}
int main(int argc,char**argv){
  int seed=argc>1?atoi(argv[1]):1; long iters=argc>2?atol(argv[2]):2000000; double lam=argc>3?atof(argv[3]):8.0; double TEMP=argc>4?atof(argv[4]):1.0;
  srand(seed);
  { int q=19; int chi[19]; for(int a=0;a<q;a++)chi[a]=-1; chi[0]=0; for(int a=1;a<q;a++)chi[(a*a)%q]=1;
    int H[N][N]; for(int i=0;i<N;i++)for(int j=0;j<N;j++){ int v; if(i==0&&j==0)v=1; else if(i==0)v=1; else if(j==0)v=-1; else if(i==j)v=1; else v=chi[((i-j)%q+q)%q]; H[i][j]=v; }
    for(int i=0;i<N;i++) if(rand()&1) for(int j=0;j<N;j++)H[i][j]=-H[i][j];
    for(int j=0;j<N;j++) if(rand()&1) for(int i=0;i<N;i++)H[i][j]=-H[i][j];
    for(int i=0;i<N;i++)for(int j=0;j<N;j++)M[i][j]=H[i][j]>0; }
  int V,sp,en,w; eval(&V,&sp,&en,&w);
  double cur=1.0*V+0.01*(sp-lam*en); int bestgap=1<<30; int found=0;
  for(long it=0;it<iters;it++){
    double T=TEMP*(1.0-(double)it/iters)+0.02; static int minV=1<<30; if(V<minV){minV=V; if(V<6) {printf("V=%d\n",V);fflush(stdout);} }
    int y=rand()%N,i=rand()%N; M[y][i]^=1;
    int V2,sp2,en2,w2; eval(&V2,&sp2,&en2,&w2);
    double nw=1.0*V2+0.01*(sp2-lam*en2);
    if(nw<=cur || exp((cur-nw)/T)>(double)rand()/RAND_MAX){ cur=nw;V=V2;sp=sp2;en=en2;w=w2;
      if(V==0){ found++; int gap=sp-8*en+60+((w&1)?14:0); if(gap<bestgap){bestgap=gap; printf("feasible: sp=%d en=%d w=%d  slack(sp-8en+60[+14 odd])=%d\n",sp,en,w,gap); fflush(stdout);} }
    } else M[y][i]^=1;
  }
  printf("seed %d done, feasible visits %d, min slack %d\n",seed,found,bestgap);
}
