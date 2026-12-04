// Exhaustive version of the critic's Conjecture A test (critic-report.md, Y2).
// 16 x 20 x 3 stacks whose six slots are all affine planes on the 16 common rows: E01 = plane 0 with
// column c = line c; slots E02,E12,F01,F02,F12 use planes combo[0..4] from planes.txt. A 17th row is legal
// iff in every slot its support lies in one parallel class K_s of that slot; it can carry a constant cell
// at column c* iff c* lies in all three E classes (or all three F classes) and every column lies in some K_s.
// For every plane choice we ask: is there ANY labelling (exact cover) admitting such a row?
// Search: fix type, c*, the six classes; keep only column options compatible with them; exact cover DFS.
// Usage: ./const17 lo hi [all]   (combo[0] in lo..hi; "all" = do not stop at the first hit per combo)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int NP; int PL[4096][20];
typedef struct { unsigned char l[5]; } Opt;
static Opt opts[20][20000]; static int nopt[20];
static Opt fopt[20][20000]; static int nf[20]; static int order[20];
static unsigned used[5]; static long long leaves, dfscalls;
static int found;
static int cls(int j){ return j/4; }
static void dfs(int d){ if(found) return; dfscalls++; if(d==20){ leaves++; found=1; return; }
  int c=order[d];
  for(int i=0;i<nf[c];i++){ Opt*o=&fopt[c][i]; int ok=1; for(int k=0;k<5;k++) if(used[k]>>o->l[k]&1){ok=0;break;} if(!ok) continue;
    for(int k=0;k<5;k++) used[k]|=1u<<o->l[k]; dfs(d+1); for(int k=0;k<5;k++) used[k]&=~(1u<<o->l[k]); if(found) return; } }
// try one (type, cstar, d[6]); return 1 if a labelling exists
static int trycase(int type,int cs,const int*dd){
  for(int c=0;c<20;c++){ nf[c]=0;
    for(int i=0;i<nopt[c];i++){ Opt*o=&opts[c][i];
      int in[6]; in[0]=(cls(c)==dd[0]); for(int k=0;k<5;k++) in[k+1]=(cls(o->l[k])==dd[k+1]);
      if(c==cs){ if(type==0 && !(in[0]&&in[1]&&in[2])) continue; if(type==1 && !(in[3]&&in[4]&&in[5])) continue; }
      if(!(in[0]||in[1]||in[2]||in[3]||in[4]||in[5])) continue;
      fopt[c][nf[c]++]=*o; }
    if(nf[c]==0) return 0; }
  for(int i=0;i<20;i++) order[i]=i;
  for(int i=0;i<20;i++)for(int j=i+1;j<20;j++) if(nf[order[j]]<nf[order[i]]){int t=order[i];order[i]=order[j];order[j]=t;}
  memset(used,0,sizeof used); found=0; dfs(0); return found; }
int main(int argc,char**argv){
  FILE*f=fopen("planes.txt","r"); if(fscanf(f,"%d",&NP)!=1) return 1;
  for(int i=0;i<NP;i++)for(int j=0;j<20;j++) if(fscanf(f,"%d",&PL[i][j])!=1) return 1;
  int lo=atoi(argv[1]),hi=atoi(argv[2]); int all=argc>3;
  int combo[5]; long long nfeas=0, nhit=0, ncases=0;
  for(combo[0]=lo;combo[0]<=hi;combo[0]++) for(combo[1]=0;combo[1]<NP;combo[1]++) for(combo[2]=0;combo[2]<NP;combo[2]++) for(combo[3]=0;combo[3]<NP;combo[3]++) for(combo[4]=0;combo[4]<NP;combo[4]++){
    int dead=0;
    for(int c=0;c<20&&!dead;c++){ int L=PL[0][c]; nopt[c]=0;
      for(int a2=0;a2<20;a2++){ int A2=PL[combo[0]][a2]; int T=L&A2;
        for(int a3=0;a3<20;a3++){ int A3=PL[combo[1]][a3]; if((L&A3)!=T||(A2&A3)!=T) continue; int U=L|A2|A3; int t=__builtin_popcount(T);
          for(int b1=0;b1<20;b1++){ int B1=PL[combo[2]][b1]; if(B1&U) continue;
            for(int b2=0;b2<20;b2++){ int B2=PL[combo[3]][b2]; if(B2&U) continue; int Tp=B1&B2; if(__builtin_popcount(Tp)!=4-t) continue;
              for(int b3=0;b3<20;b3++){ int B3=PL[combo[4]][b3]; if(B3&U) continue; if((B1&B3)!=Tp||(B2&B3)!=Tp) continue;
                Opt*o=&opts[c][nopt[c]++]; o->l[0]=a2;o->l[1]=a3;o->l[2]=b1;o->l[3]=b2;o->l[4]=b3; } } } } }
      if(nopt[c]==0) dead=1; }
    if(dead) continue;
    // is there any labelling at all? (all classes "free": use type -1 trick: plain exact cover)
    { for(int c=0;c<20;c++){ nf[c]=nopt[c]; memcpy(fopt[c],opts[c],sizeof(Opt)*nopt[c]); }
      for(int i=0;i<20;i++) order[i]=i;
      for(int i=0;i<20;i++)for(int j=i+1;j<20;j++) if(nf[order[j]]<nf[order[i]]){int t=order[i];order[i]=order[j];order[j]=t;}
      memset(used,0,sizeof used); found=0; dfs(0); if(!found) continue; }
    nfeas++; int hit=0; long long cc=0;
    for(int type=0;type<2&&(!hit||all);type++) for(int cs=0;cs<20&&(!hit||all);cs++){
      int dd[6];
      for(dd[0]=0;dd[0]<5;dd[0]++) for(dd[1]=0;dd[1]<5;dd[1]++) for(dd[2]=0;dd[2]<5;dd[2]++)
      for(dd[3]=0;dd[3]<5;dd[3]++) for(dd[4]=0;dd[4]<5;dd[4]++) for(dd[5]=0;dd[5]<5;dd[5]++){
        if(type==0 && dd[0]!=cls(cs)) continue;
        cc++;
        if(trycase(type,cs,dd)){ hit++; printf("HIT combo %d %d %d %d %d type %c cstar %d classes %d %d %d %d %d %d\n",combo[0],combo[1],combo[2],combo[3],combo[4],type?'F':'E',cs,dd[0],dd[1],dd[2],dd[3],dd[4],dd[5]); fflush(stdout); if(!all) goto done; } } }
    done:
    ncases+=cc; if(hit) nhit++;
    printf("combo %d %d %d %d %d feasible; cases tried %lld; constant-cell 17th row %s\n",combo[0],combo[1],combo[2],combo[3],combo[4],cc,hit?"EXISTS":"none"); fflush(stdout);
  }
  printf("SUMMARY feasible plane choices %lld, with a constant-cell 17th row %lld, cases %lld, dfs calls %lld\n",nfeas,nhit,ncases,dfscalls);
}
