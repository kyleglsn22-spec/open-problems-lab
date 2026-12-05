// read bipartite graph6 (n1 points, n2 edges) from stdin; print those with tau >= T
#include <stdio.h>
#include <string.h>
#include <stdlib.h>
int n1,n2,T; unsigned long long E[64]; int m;
int hit(unsigned long long cov,int k){ // can cover all with k more vertices?
  int i; for(i=0;i<m;i++) if(!(E[i]&cov)) break;
  if(i==m) return 1; if(k==0) return 0;
  unsigned long long e=E[i];
  while(e){unsigned long long b=e&-e; if(hit(cov|b,k-1)) return 1; e^=b;}
  return 0;
}
int main(int argc,char**argv){
  n1=atoi(argv[1]);n2=atoi(argv[2]);T=atoi(argv[3]);
  char line[4096]; long cnt=0,out=0;
  while(fgets(line,sizeof line,stdin)){
    int len=strlen(line); while(len&&(line[len-1]=='\n'||line[len-1]=='\r')) line[--len]=0;
    char*p=line; int n=p[0]-63; p++;
    if(n!=n1+n2){fprintf(stderr,"bad n\n");return 1;}
    m=n2; for(int i=0;i<m;i++)E[i]=0;
    int bit=0; // upper triangle column-wise: for j=1..n-1, i=0..j-1
    int k=0;
    for(int j=1;j<n;j++) for(int i=0;i<j;i++){
      int byte=k/6, sh=5-(k%6); int b=((p[byte]-63)>>sh)&1; k++;
      if(b && i<n1 && j>=n1) E[j-n1]|=1ULL<<i;
    }
    cnt++;
    if(!hit(0,T-1)){ puts(line); out++; }
  }
  fprintf(stderr,"read %ld out %ld\n",cnt,out);
}
