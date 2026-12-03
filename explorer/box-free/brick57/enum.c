// enumerate 5x7 0/1 layers (ordered rows, row0 has bit0 = 0 for complement) with exactly T mono rectangles
#include <stdio.h>
#include <stdlib.h>
int c[128][128];
int main(int argc,char**argv){int T=atoi(argv[1]);
 for(int a=0;a<128;a++)for(int b=0;b<128;b++){int o=__builtin_popcount(a&b),z=__builtin_popcount(~a&~b&127);c[a][b]=o*(o-1)/2+z*(z-1)/2;}
 long n=0;int r[5];
 for(r[0]=0;r[0]<128;r[0]+=2)for(r[1]=0;r[1]<128;r[1]++){int s1=c[r[0]][r[1]];if(s1>T)continue;
 for(r[2]=0;r[2]<128;r[2]++){int s2=s1+c[r[0]][r[2]]+c[r[1]][r[2]];if(s2>T)continue;
 for(r[3]=0;r[3]<128;r[3]++){int s3=s2+c[r[0]][r[3]]+c[r[1]][r[3]]+c[r[2]][r[3]];if(s3>T)continue;
 for(r[4]=0;r[4]<128;r[4]++){int s4=s3+c[r[0]][r[4]]+c[r[1]][r[4]]+c[r[2]][r[4]]+c[r[3]][r[4]];if(s4!=T)continue;
  n++; printf("%d %d %d %d %d\n",r[0],r[1],r[2],r[3],r[4]);}}}}
 fprintf(stderr,"count %ld\n",n);}
