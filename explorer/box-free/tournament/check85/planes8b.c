// All affine planes of order 4 on the 16 points sharing >= MINSH lines with the standard plane (std.txt).
// For each subset S of standard lines with |S| >= MINSH, count completions of S to a 2-(16,4,1) design using
// only NON-standard 4-sets (so S is exactly the shared set and nothing is counted twice).
#include <stdio.h>
#include <stdlib.h>
int STDL[20]; int MINSH; int blocks[1820]; int nb; int isstd[1820];
int pairblk[16][16][1820]; int npb[16][16];
int covered[16][16]; int chosen[20]; long long nsol; int base[20]; int nbase;
static void out(int k){ int s[20]; for(int i=0;i<nbase;i++) s[i]=base[i]; for(int i=nbase;i<20;i++) s[i]=blocks[chosen[i]];
  for(int i=0;i<20;i++)for(int j=i+1;j<20;j++) if(s[j]<s[i]){int t=s[i];s[i]=s[j];s[j]=t;}
  for(int i=0;i<20;i++) printf("%d%c",s[i],i==19?'\n':' '); }
static void dfs(int k){
  if(k==20){ nsol++; out(k); return; }
  int a=-1,b=-1;
  for(int i=0;i<16&&a<0;i++) for(int j=i+1;j<16;j++) if(!covered[i][j]){a=i;b=j;break;}
  for(int t=0;t<npb[a][b];t++){ int bi=pairblk[a][b][t]; if(isstd[bi]) continue; int m=blocks[bi]; int p[4],q=0;
    for(int i=0;i<16;i++) if(m>>i&1) p[q++]=i;
    int ok=1; for(int x=0;x<4&&ok;x++) for(int y=x+1;y<4;y++) if(covered[p[x]][p[y]]){ok=0;break;}
    if(!ok) continue;
    for(int x=0;x<4;x++) for(int y=x+1;y<4;y++) covered[p[x]][p[y]]=1;
    chosen[k]=bi; dfs(k+1);
    for(int x=0;x<4;x++) for(int y=x+1;y<4;y++) covered[p[x]][p[y]]=0; } }
int main(int argc,char**argv){ MINSH=atoi(argv[1]); FILE*f=fopen("std.txt","r"); for(int i=0;i<20;i++) if(fscanf(f,"%d",&STDL[i])!=1) return 1;
  for(int m=0;m<(1<<16);m++) if(__builtin_popcount(m)==4){ blocks[nb]=m; isstd[nb]=0; for(int i=0;i<20;i++) if(STDL[i]==m) isstd[nb]=1;
      for(int i=0;i<16;i++) for(int j=i+1;j<16;j++) if((m>>i&1)&&(m>>j&1)) pairblk[i][j][npb[i][j]++]=nb; nb++; }
  for(int S=0;S<(1<<20);S++){ if(__builtin_popcount(S)<MINSH) continue;
    for(int i=0;i<16;i++)for(int j=0;j<16;j++) covered[i][j]=0; nbase=0;
    for(int i=0;i<20;i++) if(S>>i&1){ int m=STDL[i]; base[nbase++]=m; for(int x=0;x<16;x++) for(int y=x+1;y<16;y++) if((m>>x&1)&&(m>>y&1)) covered[x][y]=1; }
    dfs(nbase); }
  fprintf(stderr,"planes sharing >= %d lines with standard: %lld\n",MINSH,nsol); }
