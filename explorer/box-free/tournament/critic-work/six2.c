// six affine planes on 16 points with common column labelling (16x20x3 stacks with all six slots = AG(2,4)),
// planes restricted to: standard AG(2,4) and its 10 derived planes. E01 = standard with fixed labelling.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int PL[11][20]; 
typedef struct { unsigned char l[5]; unsigned char t; } Opt;
Opt opts[20][20000]; int nopt[20]; int order[20];
int combo[5]; long long nsol; long long cap=1000000; int perprint=1; int seed=0; int chosen[20]; int printed=0;
unsigned used[5];
long long thist[5];
static void dfs(int d){ if(nsol>=cap) return; if(d==20){ nsol++; 
    if(printed<perprint){ printed++; printf("SOLUTION combo %d %d %d %d %d :",combo[0],combo[1],combo[2],combo[3],combo[4]);
      for(int c=0;c<20;c++){ Opt*o=&opts[c][chosen[c]]; printf(" [c%d t%d: %d %d %d %d %d]",c,o->t,o->l[0],o->l[1],o->l[2],o->l[3],o->l[4]); } printf("\n"); }
    return; }
  int c=order[d];
  for(int i=0;i<nopt[c];i++){ Opt*o=&opts[c][i]; int ok=1; for(int k=0;k<5;k++) if(used[k]>>o->l[k]&1){ok=0;break;} if(!ok) continue;
    for(int k=0;k<5;k++) used[k]|=1u<<o->l[k]; chosen[c]=i; dfs(d+1); for(int k=0;k<5;k++) used[k]&=~(1u<<o->l[k]); if(nsol>=cap) return; } }
int main(int argc,char**argv){ FILE*f=fopen("planes.txt","r"); for(int i=0;i<11;i++)for(int j=0;j<20;j++) fscanf(f,"%d",&PL[i][j]);
  int lo=atoi(argv[1]),hi=atoi(argv[2]); long long ncombo=0,nfeas=0,nwith=0; int verbose=argc>3; if(argc>4){ cap=atoll(argv[4]); } if(argc>5){ seed=atoi(argv[5]); srand(seed);} 
  for(combo[0]=lo;combo[0]<=hi;combo[0]++) for(combo[1]=0;combo[1]<11;combo[1]++) for(combo[2]=0;combo[2]<11;combo[2]++) for(combo[3]=0;combo[3]<11;combo[3]++) for(combo[4]=0;combo[4]<11;combo[4]++){
    ncombo++; int dead=0;
    for(int c=0;c<20&&!dead;c++){ int L=PL[0][c]; nopt[c]=0;
      for(int a2=0;a2<20;a2++){ int A2=PL[combo[0]][a2]; int T=L&A2;
        for(int a3=0;a3<20;a3++){ int A3=PL[combo[1]][a3]; if((L&A3)!=T||(A2&A3)!=T) continue; int U=L|A2|A3; int t=__builtin_popcount(T);
          for(int b1=0;b1<20;b1++){ int B1=PL[combo[2]][b1]; if(B1&U) continue;
            for(int b2=0;b2<20;b2++){ int B2=PL[combo[3]][b2]; if(B2&U) continue; int Tp=B1&B2; if(__builtin_popcount(Tp)!=4-t) continue;
              for(int b3=0;b3<20;b3++){ int B3=PL[combo[4]][b3]; if(B3&U) continue; if((B1&B3)!=Tp||(B2&B3)!=Tp) continue;
                Opt*o=&opts[c][nopt[c]++]; o->l[0]=a2;o->l[1]=a3;o->l[2]=b1;o->l[3]=b2;o->l[4]=b3;o->t=t; } } } } }
      if(nopt[c]==0) dead=1; }
    if(dead) continue; nfeas++;
    // order columns by option count
    for(int i=0;i<20;i++) order[i]=i; for(int i=0;i<20;i++)for(int j=i+1;j<20;j++) if(nopt[order[j]]<nopt[order[i]]){int t=order[i];order[i]=order[j];order[j]=t;}
    nsol=0; printed=0; memset(used,0,sizeof used); if(seed){ for(int c=0;c<20;c++) for(int i=nopt[c]-1;i>0;i--){ int j=rand()%(i+1); Opt t=opts[c][i]; opts[c][i]=opts[c][j]; opts[c][j]=t; } } dfs(0);
    if(nsol){ nwith++; if(verbose||(combo[0]||combo[1]||combo[2]||combo[3]||combo[4])) printf("combo %d %d %d %d %d: solutions %lld%s (min/max options per column %d/%d)\n",combo[0],combo[1],combo[2],combo[3],combo[4],nsol,nsol>=cap?"+":"",nopt[order[0]],nopt[order[19]]); fflush(stdout);} }
  printf("combos %lld, with options in every column %lld, with solutions %lld\n",ncombo,nfeas,nwith); }
