// Pattern (i) for a C4-free 20x20 with 94 ones (see proposals.md, Proposal 1).
// F = 14 full columns ("points" 0..13, 0=p, 1=p'), rows = 20 "lines": ten of size 4, ten of size 3 on F,
// every pair of points on exactly one line except {p,p'} on none.  Then 6 more columns of degree 4.
// Exhaustive: lines through p fixed (wlog), lines through p' enumerated, the rest by exact cover of pairs.
#include <stdio.h>
#include <string.h>
typedef unsigned int u32;
#define PC __builtin_popcount
u32 row[20]; int nrow;
int cov[14][14];
long long nF=0, nSol=0, nodes=0;
static int can(u32 m){ for(int a=0;a<14;a++) if(m>>a&1) for(int b=a+1;b<14;b++) if(m>>b&1) if(cov[a][b]) return 0; return 1; }
static void put(u32 m,int v){ for(int a=0;a<14;a++) if(m>>a&1) for(int b=a+1;b<14;b++) if(m>>b&1) cov[a][b]=cov[b][a]=v; }
// D columns
u32 dcol[2000]; int ndc; int rdeg[20]; u32 chosen[6];
static int dsearch(int depth,int start){
  if(depth==6) return 1;
  for(int a=start;a<ndc;a++){ u32 m=dcol[a]; int ok=1;
    for(int b=0;b<depth;b++) if(PC(m&chosen[b])>1){ok=0;break;}
    if(!ok) continue;
    for(int r=0;r<20;r++) if((m>>r&1)&&rdeg[r]>=5){ok=0;break;}
    if(!ok) continue;
    chosen[depth]=m; for(int r=0;r<20;r++) if(m>>r&1) rdeg[r]++;
    int res=dsearch(depth+1,a+1);
    for(int r=0;r<20;r++) if(m>>r&1) rdeg[r]--;
    if(res) return 1; }
  return 0;
}
static void fcomplete(void){
  nF++;
  ndc=0;
  for(int a=0;a<20;a++)for(int b=a+1;b<20;b++){ if(row[a]&row[b]) continue;
    for(int c=b+1;c<20;c++){ if((row[a]|row[b])&row[c]) continue;
      for(int d=c+1;d<20;d++){ if((row[a]|row[b]|row[c])&row[d]) continue;
        dcol[ndc++]=(1u<<a)|(1u<<b)|(1u<<c)|(1u<<d); }}}
  for(int r=0;r<20;r++) rdeg[r]=PC(row[r]);
  if(nF<=3) fprintf(stderr,"F-structure %lld: %d candidate D-columns\n",nF,ndc);
  if(ndc>=6 && dsearch(0,0)){
    nSol++;
    if(nSol<=2){ printf("SOLUTION (rows; cols 0..13 = F, 14..19 = D)\n");
      for(int r=0;r<20;r++){ for(int c=0;c<14;c++) putchar((row[r]>>c&1)?'1':'0');
        for(int k=0;k<6;k++) putchar((chosen[k]>>r&1)?'1':'0'); putchar('\n'); } fflush(stdout); }
  }
}
int n4left,n3left;
static void cover(void){
  nodes++;
  int a=-1,b=-1;
  for(int x=2;x<14&&a<0;x++)for(int y=x+1;y<14;y++) if(!cov[x][y]){a=x;b=y;break;}
  if(a<0){ if(n4left==0&&n3left==0) fcomplete(); return; }
  // line through a,b : size 3 or 4, inside points 2..13
  u32 base=(1u<<a)|(1u<<b);
  for(int c=2;c<14;c++){ if(c==a||c==b) continue; if(cov[a][c]||cov[b][c]) continue;
    if(n3left>0){ u32 m=base|(1u<<c);
      if(c>b || 1){ // each 3-line generated once per choice of c; avoid duplicates: require c > b (a,b is lexicographically first uncovered pair => a,b are two smallest? a is smallest point with uncovered pair, b smallest partner; c>b ensured since pairs (a,c) uncovered with c<b impossible)
        if(c>b){ row[nrow++]=m; put(m,1); n3left--; cover(); n3left++; put(m,0); nrow--; } } }
    if(n4left>0 && c>b){ for(int d=c+1;d<14;d++){ if(cov[a][d]||cov[b][d]||cov[c][d]) continue;
        u32 m=base|(1u<<c)|(1u<<d); row[nrow++]=m; put(m,1); n4left--; cover(); n4left++; put(m,0); nrow--; } }
  }
}
// lines through p' (point 1): partition of points 2..13 into two 3-sets and three 2-sets, each pair uncovered
static void thru(int k,u32 used){
  if(k==5){ n4left=6; n3left=4; cover(); return; }
  int sz = k<2?3:2;
  int f=-1; for(int x=2;x<14;x++) if(!(used>>x&1)){f=x;break;}
  // to avoid ordering duplicates: lines are generated in order of smallest element within same size class is awkward; simple way: choose any set of size sz containing... use canonical: for k in {0,1}: 3-sets with increasing min; for k>=2: 2-sets with increasing min (set containing smallest unused among remaining after 3-sets chosen)
  if(k<2){
    static int lastmin[2];
    for(int x=(k==0?2:lastmin[0]+1);x<14;x++){ if(used>>x&1) continue;
      for(int y=x+1;y<14;y++){ if((used>>y&1)||cov[x][y]) continue;
        for(int z=y+1;z<14;z++){ if((used>>z&1)||cov[x][z]||cov[y][z]) continue;
          u32 m=(1u<<x)|(1u<<y)|(1u<<z); lastmin[k]=x;
          row[nrow++]=m|2u; put(m,1); thru(k+1,used|m); put(m,0); nrow--; }}}
  } else {
    for(int y=f+1;y<14;y++){ if((used>>y&1)||cov[f][y]) continue;
      u32 m=(1u<<f)|(1u<<y); row[nrow++]=m|2u; put(m,1); thru(k+1,used|m); put(m,0); nrow--; }
  }
}
int main(){
  u32 L[5]={ (1u<<2)|(1u<<3)|(1u<<4), (1u<<5)|(1u<<6)|(1u<<7), (1u<<8)|(1u<<9), (1u<<10)|(1u<<11), (1u<<12)|(1u<<13)};
  for(int i=0;i<5;i++){ row[nrow++]=L[i]|1u; put(L[i],1); }
  thru(0,3u);
  printf("F-structures (labelled, lines through p fixed): %lld   with 6 D-columns: %lld   cover nodes: %lld\n",nF,nSol,nodes);
}
