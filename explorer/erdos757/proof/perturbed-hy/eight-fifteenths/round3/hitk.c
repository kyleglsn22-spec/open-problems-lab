#include <stdio.h>
#include <stdlib.h>
typedef unsigned long long u64; int m; u64 E[128];
int hit(u64 cov,int k){int i;for(i=0;i<m;i++)if(!(E[i]&cov))break;if(i==m)return 1;if(!k)return 0;u64 e=E[i];while(e){u64 b=e&-e;if(hit(cov|b,k-1))return 1;e^=b;}return 0;}
int main(){int k;while(scanf("%d %d",&m,&k)==2){for(int i=0;i<m;i++){int a,b,c;scanf("%d %d %d",&a,&b,&c);E[i]=(1ULL<<a)|(1ULL<<b)|(1ULL<<c);}printf("%d\n",hit(0,k));fflush(stdout);}}
