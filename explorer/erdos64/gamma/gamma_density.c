// Exhaustive: does a 2-degenerate graph on h vertices with deficiency 2h-e <= S and no cycle of
// length 4,8,16,32 exist? Build in elimination-reverse order: vertex i joins <=2 earlier vertices.
// No symmetry pruning (key[] is only bookkeeping). Every 2-degenerate graph has such a build order. See README.md.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXN 40
int n, H, S, adj[MAXN][MAXN], deg[MAXN];
long long nodes; int found;
int seen[MAXN]; unsigned long long lens; // bitmask of path lengths
void dfs(int u,int b,int d){ if(d>62) return; if(u==b){lens|=1ULL<<d;return;} seen[u]=1;
  for(int k=0;k<deg[u];k++){int w=adj[u][k]; if(!seen[w]) dfs(w,b,d+1);} seen[u]=0;}
int okpair(int a,int b){ // adding z~a,b: cycles len = pathlen+2
  lens=0; memset(seen,0,sizeof seen); dfs(a,b,0);
  unsigned long long bad=(1ULL<<2)|(1ULL<<6)|(1ULL<<14)|(1ULL<<30)|(1ULL<<62);
  return (lens&bad)==0; }
int key[MAXN];
void add(int z,int a){adj[z][deg[z]++]=a; adj[a][deg[a]++]=z;}
void rem(int z,int a){deg[z]--; deg[a]--;}
int G[MAXN][MAXN];
void rec(int z,int def){
  nodes++;
  if(found) return;
  if(z==H){found=1; printf("found h=%d def=%d:",H,def); for(int i=0;i<H;i++)for(int k=0;k<deg[i];k++)if(adj[i][k]<i)printf(" %d-%d",adj[i][k],i); printf("\n"); return;}
  // options: 2 back edges (def+0), 1 (def+1), 0 (def+2)
  for(int a=0;a<z && !found;a++) for(int b=a+1;b<z && !found;b++){
    int k=a*MAXN+b;
    if(!okpair(a,b)) continue;
    add(z,a); add(z,b); key[z]=k; rec(z+1,def); rem(z,b); rem(z,a); }
  if(def+1<=S) for(int a=0;a<z && !found;a++){ add(z,a); key[z]=-1; rec(z+1,def+1); rem(z,a);} 
  if(def+2<=S){ key[z]=-1; rec(z+1,def+2);}
}
int main(int c,char**v){H=atoi(v[1]); S=atoi(v[2]);
  memset(deg,0,sizeof deg); key[0]=-1; // vertex 0: def 2
  rec(1,2); 
  printf("h=%d S=%d found=%d nodes=%lld\n",H,S,found,nodes); }
