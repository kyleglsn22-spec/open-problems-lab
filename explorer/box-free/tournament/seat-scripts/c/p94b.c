// Search: C4-free 20x20, 94 ones, 14 columns of degree 5 two of which (c0,c1) share no row, 6 columns of degree 4,
// all row degrees <=5.  (Pattern (i): not embeddable in PG(2,4).)  Columns are 20-bit row masks.
#include <stdio.h>
#include <stdlib.h>
#include <time.h>
typedef unsigned int u32;
#define PC __builtin_popcount
u32 cand[4000]; int nc;
u32 col[20]; int rk[20]; int cap[20]={4,4,3,3,3,4,4,3,3,3,4,4,4,4,4,4,3,3,3,3};
u32 dc[5000]; int nd;
long long nodes=0, fdone=0, sols=0; long long maxnodes;
int dsel[6];
static int dsearch(int depth,int start,u32*list,int n){
  if(depth==6){ return 1; }
  for(int a=start;a<n;a++){
    u32 m=list[a]; int ok=1;
    for(int b=0;b<depth;b++) if(PC(m&col[14+b])>1){ok=0;break;}
    if(!ok) continue;
    for(int r=0;r<20;r++) if((m>>r&1)&&rk[r]>=5){ok=0;break;}
    if(!ok) continue;
    col[14+depth]=m; for(int r=0;r<20;r++) if(m>>r&1) rk[r]++;
    if(dsearch(depth+1,a+1,list,n)) return 1;
    for(int r=0;r<20;r++) if(m>>r&1) rk[r]--;
  }
  return 0;
}
static int fsearch(int depth,int start){
  nodes++;
  if(maxnodes && nodes>maxnodes) return -1;
  if(depth==14){
    fdone++;
    // D columns: 4-subsets with AND<=1 against all F columns
    static u32 list[5000]; int n=0;
    for(int a=0;a<nd;a++){ u32 m=dc[a]; int ok=1;
      for(int b=0;b<14;b++) if(PC(m&col[b])>1){ok=0;break;}
      if(ok){ for(int r=0;r<20;r++) if((m>>r&1)&&rk[r]>=5){ok=0;break;} }
      if(ok) list[n++]=m; }
    if(n>=6 && dsearch(0,0,list,n)){
      sols++; printf("SOLUTION\n");
      for(int r=0;r<20;r++){ for(int c=0;c<20;c++) putchar((col[c]>>r&1)?'1':'0'); putchar('\n'); }
      fflush(stdout); return 1; }
    return 0;
  }
  for(int a=start;a<nc;a++){
    u32 m=cand[a]; int ok=1;
    for(int b=2;b<depth;b++) if(PC(m&col[b])!=1){ok=0;break;}
    if(!ok) continue;
    for(int r=0;r<20;r++) if((m>>r&1)&&rk[r]>=cap[r]){ok=0;break;}
    if(!ok) continue;
    col[depth]=m; for(int r=0;r<20;r++) if(m>>r&1) rk[r]++;
    // feasibility: remaining columns need: each row k in {3,4} at end
    int rem=13-depth, need=0, ok2=1;
    for(int r=0;r<20;r++){ need+=cap[r]-rk[r]; }
    if(need!=rem*5) ok2=0;
    int res=0;
    if(ok2) res=fsearch(depth+1,a+1);
    for(int r=0;r<20;r++) if(m>>r&1) rk[r]--;
    if(res) return res;
  }
  return 0;
}
int main(int argc,char**argv){
  maxnodes = argc>1? atoll(argv[1]):0;
  int seed = argc>2? atoi(argv[2]):0;
  col[0]=0x1F; col[1]=0x3E0;
  for(int r=0;r<10;r++) rk[r]=1;
  for(int a=0;a<5;a++)for(int b=5;b<10;b++)
    for(int x=10;x<20;x++)for(int y=x+1;y<20;y++)for(int z=y+1;z<20;z++)
      cand[nc++]=(1u<<a)|(1u<<b)|(1u<<x)|(1u<<y)|(1u<<z);
  if(seed){ srand(seed); for(int i=nc-1;i>0;i--){int j=rand()%(i+1);u32 t=cand[i];cand[i]=cand[j];cand[j]=t;} }
  for(int a=0;a<20;a++)for(int b=a+1;b<20;b++)for(int c=b+1;c<20;c++)for(int d=c+1;d<20;d++){
    u32 m=(1u<<a)|(1u<<b)|(1u<<c)|(1u<<d);
    if(PC(m&col[0])>1||PC(m&col[1])>1) continue; dc[nd++]=m; }
  fprintf(stderr,"nc=%d nd=%d\n",nc,nd);
  int res;
  if(0){ // symmetry: first new column fixed
    col[2]=(1u<<0)|(1u<<5)|(1u<<10)|(1u<<11)|(1u<<12); for(int r=0;r<20;r++) if(col[2]>>r&1) rk[r]++;
    res=fsearch(3,0);
  } else res=fsearch(2,0);
  printf("result=%d nodes=%lld Fcomplete=%lld\n",res,nodes,fdone);
}
