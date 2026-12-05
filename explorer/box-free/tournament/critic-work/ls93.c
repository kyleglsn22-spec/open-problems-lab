// Y8 degree-6 branch: 19 lines on 14 points, sizes per pattern, pairwise <=1 common point,
// A: 4^11 3^8 with exactly one uncovered pair {0,1};  B: 4^12 3^6 2^1 ({0,1} the 2-line), all covered;  C: 5^1 4^9 3^9 (5-line {0,1,2,3,4}), all covered.
// point degree <= 6.  Lines through point 0 fixed by 'cas'. Then 6-colour the lines (intersecting lines differ, class size <=5).
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int cov[14][14],deg[14],n4,n3,c4,c3; long long sols=0,nodes=0,colourable=0;
int L[19][5],Ls[19],nl=0; int MAXD=6;
long long hist[4096]; char hkey[4096][64]; int nh=0;
static void rec_key(const char*k){ for(int i=0;i<nh;i++) if(!strcmp(hkey[i],k)){hist[i]++;return;} strcpy(hkey[nh],k); hist[nh++]=1; }
int inter[19][19]; int col[19]; int csz[6]; int foundcol; int bestsz[8][6]; int nbest;
static int cmpi(const void*a,const void*b){return *(int*)b-*(int*)a;}
static void colour(int i,int used){ // enumerate colourings up to colour relabel; record class-size multisets
  if(i==nl){ int s[6]; memcpy(s,csz,sizeof s); qsort(s,6,sizeof(int),cmpi); for(int k=0;k<nbest;k++) if(!memcmp(bestsz[k],s,sizeof s)) return; if(nbest<8){memcpy(bestsz[nbest++],s,sizeof s);} return; }
  for(int c=0;c<6&&c<=used;c++){ if(csz[c]>=5) continue; int ok=1; for(int j=0;j<i;j++) if(col[j]==c&&inter[i][j]){ok=0;break;} if(!ok) continue;
    col[i]=c; csz[c]++; colour(i+1, c==used?used+1:used); csz[c]--; } }
static void check(){ sols++;
  for(int i=0;i<nl;i++)for(int j=0;j<nl;j++){ int x=0; if(i!=j) for(int a=0;a<Ls[i];a++)for(int b=0;b<Ls[j];b++) if(L[i][a]==L[j][b]) x=1; inter[i][j]=x; }
  nbest=0; memset(csz,0,sizeof csz); colour(0,0);
  int d[14]; memcpy(d,deg,sizeof d); qsort(d,14,sizeof(int),cmpi);
  char key[64]; 
  if(nbest==0){ sprintf(key,"notcolourable deg %d%d..%d%d",d[0],d[1],d[12],d[13]); rec_key(key); return; }
  colourable++;
  for(int k=0;k<nbest;k++){ sprintf(key,"classes %d%d%d%d%d%d degs max%d min%d n4=%d",bestsz[k][0],bestsz[k][1],bestsz[k][2],bestsz[k][3],bestsz[k][4],bestsz[k][5],d[0],d[13], (int)(d[13]==4)+(d[12]==4)); rec_key(key); }
}
static int canadd(int *p,int k){ for(int a=0;a<k;a++){ if(deg[p[a]]>=MAXD) return 0; for(int b=a+1;b<k;b++) if(cov[p[a]][p[b]]) return 0;} return 1;}
static void add(int *p,int k,int d){ for(int a=0;a<k;a++){ deg[p[a]]+=d; for(int b=a+1;b<k;b++){cov[p[a]][p[b]]+=d;cov[p[b]][p[a]]+=d;}}
  if(d>0){ for(int a=0;a<k;a++)L[nl][a]=p[a]; Ls[nl]=k; nl++; if(k==4)c4++; else if(k==3)c3++; } else { nl--; if(k==4)c4--; else if(k==3)c3--; } }
static void rec(){ nodes++;
  int p=-1,q=-1; for(int a=0;a<14&&p<0;a++)for(int b=a+1;b<14;b++) if(!cov[a][b]){p=a;q=b;break;}
  if(p<0){ if(c4==n4&&c3==n3) check(); return; }
  // remaining pairs must be coverable by remaining lines
  int unc=0; for(int a=0;a<14;a++){ int un=0; for(int b=0;b<14;b++) if(b!=a&&!cov[a][b]) un++; unc+=un; if(un>3*(MAXD-deg[a])) return; }
  unc/=2; if(unc!=6*(n4-c4)+3*(n3-c3)) return;
  int pts[4]; pts[0]=p; pts[1]=q;
  for(int r=q+1;r<14;r++){ if(r==p) continue; pts[2]=r; if(!canadd(pts,3)) continue;
    if(c3<n3){ add(pts,3,1); rec(); add(pts,3,-1); }
    if(c4<n4) for(int s=r+1;s<14;s++){ pts[3]=s; if(!canadd(pts,4)) continue; add(pts,4,1); rec(); add(pts,4,-1); } }
  // also r<q but r>p ... (p,q) is the first uncovered pair with smallest p then smallest q; other points r of the line must satisfy: pair (p,r) uncovered => r>q. So r>q suffices.
}
int main(int argc,char**argv){ char pat=argv[1][0]; int cas=atoi(argv[2]); if(argc>3) MAXD=atoi(argv[3]);
  int f4[4][4]={{0,2,3,4},{0,5,6,7},{0,8,9,10},{0,11,12,13}}; int f3[6][3]={{0,2,3},{0,4,5},{0,6,7},{0,8,9},{0,10,11},{0,12,13}};
  int m23[3][3]={{0,8,9},{0,10,11},{0,12,13}};
  if(pat=='A'){ n4=11;n3=8; cov[0][1]=cov[1][0]=9;
    if(cas==0) for(int i=0;i<4;i++) add(f4[i],4,1);
    if(cas==1){ add(f4[0],4,1);add(f4[1],4,1); for(int i=0;i<3;i++) add(m23[i],3,1);}
    if(cas==2) for(int i=0;i<6;i++) add(f3[i],3,1); }
  if(pat=='B'){ n4=12;n3=6; int z[2]={0,1}; add(z,2,1);
    if(cas==0) for(int i=0;i<4;i++) add(f4[i],4,1);
    if(cas==1){ add(f4[0],4,1);add(f4[1],4,1); for(int i=0;i<3;i++) add(m23[i],3,1);} }
  if(pat=='C'){ n4=9;n3=9; int z[5]={0,1,2,3,4}; add(z,5,1);
    int g4[3][4]={{0,5,6,7},{0,8,9,10},{0,11,12,13}};
    if(cas==0) for(int i=0;i<3;i++) add(g4[i],4,1);
    if(cas==1){ add(g4[0],4,1); for(int i=0;i<3;i++) add(m23[i],3,1);} }
  rec(); printf("pattern %c case %d maxdeg %d: structures %lld colourable(<=6 classes,size<=5) %lld nodes %lld\n",pat,cas,MAXD,sols,colourable,nodes);
  for(int i=0;i<nh;i++) printf("   %s : %lld\n",hkey[i],hist[i]); }
