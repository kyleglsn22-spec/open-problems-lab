// my own enumeration: partial linear spaces on 14 points, lines sizes 4/3/2 with given counts,
// every pair covered exactly once except optionally pair {0,1}; every point on exactly 5 lines.
// mode 0: 4^10 3^10, pair {0,1} uncovered.  mode 1: 4^11 3^8 2^1 all covered.
// No symmetry breaking besides none (mode 0) -> count all labelled solutions with pair {0,1} uncovered.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int mode; int cov[14][14]; int deg[14]; int n4,n3,n2,c4,c3,c2; long long sols=0,nodes=0;
int L[20][4], Ls[20], nl=0; long long nonbip=0;
int fixn=0;
static void check(){
  sols++;
  if(mode==1){ // intersection graph of 3-lines bipartite?
    int idx[8],m=0; for(int i=0;i<nl;i++) if(Ls[i]==3) idx[m++]=i;
    int col[8]; memset(col,-1,sizeof col); int ok=1;
    for(int s=0;s<m&&ok;s++){ if(col[s]>=0) continue; col[s]=0; int st[8],sp=0; st[sp++]=s;
      while(sp&&ok){int u=st[--sp]; for(int v=0;v<m;v++){ if(v==u) continue; int inter=0;
        for(int a=0;a<3;a++)for(int b=0;b<3;b++) if(L[idx[u]][a]==L[idx[v]][b]) inter=1;
        if(inter){ if(col[v]<0){col[v]=1-col[u]; st[sp++]=v;} else if(col[v]==col[u]) ok=0; } } } }
    if(!ok) nonbip++;
  }
}
static int canadd(int *pts,int k){ for(int a=0;a<k;a++){ if(deg[pts[a]]>=5) return 0; for(int b=a+1;b<k;b++) if(cov[pts[a]][pts[b]]) return 0;} return 1;}
static void add(int *pts,int k,int d){ for(int a=0;a<k;a++){ deg[pts[a]]+=d; for(int b=a+1;b<k;b++){cov[pts[a]][pts[b]]+=d;cov[pts[b]][pts[a]]+=d;}}
  if(d>0){ for(int a=0;a<k;a++)L[nl][a]=pts[a]; Ls[nl]=k; nl++; if(k==4)c4++; else if(k==3)c3++; else c2++; }
  else { nl--; if(k==4)c4--; else if(k==3)c3--; else c2--; } }
static void rec(){
  nodes++;
  // find first uncovered pair
  int p=-1,q=-1;
  for(int a=0;a<14&&p<0;a++)for(int b=a+1;b<14;b++) if(!cov[a][b]){p=a;q=b;break;}
  if(p<0){ if(c4==n4&&c3==n3&&c2==n2){ int ok=1; for(int a=0;a<14;a++) if(deg[a]!=5) ok=0; if(ok) check(); } return; }
  if(deg[p]>=5||deg[q]>=5) return;
  // remaining-degree feasibility: point p needs to cover its uncovered partners with 5-deg[p] lines of size<=4
  for(int a=0;a<14;a++){ int un=0; for(int b=0;b<14;b++) if(b!=a&&!cov[a][b]) un++; if(un>3*(5-deg[a])) return; if(un<(5-deg[a])) return; }
  int pts[4]; pts[0]=p; pts[1]=q;
  if(c2<n2 && canadd(pts,2)){ add(pts,2,1); rec(); add(pts,2,-1); }
  for(int r=0;r<14;r++){ if(r==p||r==q) continue; pts[2]=r; if(!canadd(pts,3)) continue;
    // to avoid duplicates: line as set containing p,q (smallest uncovered pair) : r arbitrary for size 3; for size 4 need r<s
    if(c3<n3){ add(pts,3,1); rec(); add(pts,3,-1); }
    if(c4<n4) for(int s=r+1;s<14;s++){ if(s==p||s==q) continue; pts[3]=s; if(!canadd(pts,4)) continue; add(pts,4,1); rec(); add(pts,4,-1); }
  }
}
int main(int argc,char**argv){ mode=atoi(argv[1]); int fix=argc>2?atoi(argv[2]):1;
  if(mode==0){ n4=10;n3=10;n2=0; cov[0][1]=cov[1][0]=9; // mark as covered (uncoverable)
    if(fix){ int a[4]={0,2,3,4},b[4]={0,5,6,7},c[3]={0,8,9},d[3]={0,10,11},e[3]={0,12,13};
      add(a,4,1);add(b,4,1);add(c,3,1);add(d,3,1);add(e,3,1);} }
  else { n4=11;n3=8;n2=1; if(fix){ int z[2]={0,1},a[4]={0,2,3,4},b[4]={0,5,6,7},c[4]={0,8,9,10},d[4]={0,11,12,13};
      add(z,2,1);add(a,4,1);add(b,4,1);add(c,4,1);add(d,4,1);} }
  rec(); printf("mode %d fix %d solutions %lld nodes %lld nonbipartite %lld\n",mode,fix,sols,nodes,nonbip); }
