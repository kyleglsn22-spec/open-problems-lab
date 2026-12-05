// Independent re-check of p94r.c: plain exact cover of pairs, only the five lines through p fixed.
// MODE 0: pattern (i)  (pair {p,p'} uncovered; 8 fours + 7 threes still to place)
// MODE 1: sanity instance with known solutions: AG(2,4) minus two points = 14 points, lines 4^11 3^8 2^1;
//         here p = a point on the 2-line: lines through p: {p,p'} + four 4-lines... (different fixed lines)
#include <stdio.h>
#include <stdlib.h>
typedef unsigned int u32;
int cov[14][14]; long long sols=0,nodes=0,bip=0; int n4,n3; u32 st[32]; int ns;
static int isbip(void){ u32 t[8]; int nt=0; for(int i=0;i<ns;i++) if(__builtin_popcount(st[i])==3) t[nt++]=st[i];
  int col[8]; for(int i=0;i<nt;i++) col[i]=-1; int q[8];
  for(int s0=0;s0<nt;s0++){ if(col[s0]>=0) continue; col[s0]=0; int h=0,tl=0; q[tl++]=s0;
    while(h<tl){ int u=q[h++]; for(int v=0;v<nt;v++) if(v!=u&&(t[u]&t[v])){ if(col[v]<0){col[v]=1-col[u]; q[tl++]=v;} else if(col[v]==col[u]) return 0; } } }
  return 1; }
static void put(u32 m,int v){ for(int a=0;a<14;a++) if(m>>a&1) for(int b=a+1;b<14;b++) if(m>>b&1) cov[a][b]=cov[b][a]=v; }
static void go(void){
  nodes++;
  int a=-1,b=-1;
  for(int x=1;x<14&&a<0;x++)for(int y=x+1;y<14;y++) if(!cov[x][y]){a=x;b=y;break;}
  if(a<0){ if(n4==0&&n3==0){ sols++; if(isbip()) bip++; } return; }
  for(int c=b+1;c<14;c++){ if(cov[a][c]||cov[b][c]) continue;
    if(n3>0){ u32 m=(1u<<a)|(1u<<b)|(1u<<c); put(m,1); st[ns++]=m; n3--; go(); n3++; ns--; put(m,0); }
    if(n4>0) for(int d=c+1;d<14;d++){ if(cov[a][d]||cov[b][d]||cov[c][d]) continue;
      u32 m=(1u<<a)|(1u<<b)|(1u<<c)|(1u<<d); put(m,1); st[ns++]=m; n4--; go(); n4++; ns--; put(m,0); } }
}
int main(int argc,char**argv){
  int mode=atoi(argv[1]);
  if(mode==0){
    u32 L[5]={0x1D,0xE1,0x301,0xC01,0x3001}; // {0,2,3,4},{0,5,6,7},{0,8,9},{0,10,11},{0,12,13}
    for(int i=0;i<5;i++) put(L[i],1);
    cov[0][1]=cov[1][0]=1; n4=8; n3=7;
  } else {
    // p=0 on the 2-line {0,1} and on four 4-lines: {0,2,3,4},{0,5,6,7},{0,8,9,10},{0,11,12,13}; remaining 7 fours, 8 threes
    u32 L[4]={0x1D,0xE1,0x701,0x3801};
    for(int i=0;i<4;i++) put(L[i],1);
    cov[0][1]=cov[1][0]=1; n4=7; n3=8;
  }
  go(); printf("mode %d: solutions=%lld threes-graph bipartite=%lld nodes=%lld\n",mode,sols,bip,nodes);
}
