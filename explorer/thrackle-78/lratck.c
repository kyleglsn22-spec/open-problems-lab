/* Minimal strict-RUP LRAT checker written for this audit (no RAT steps accepted).
   Usage: lratck formula.cnf proof.lrat
   Text LRAT: "<id> <lits...> 0 <hints...> 0"  or  "<id> d <ids...> 0". */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef struct { int *l; int n; } Cl;
static Cl *C = NULL; static long cap = 0;
static signed char *val; static int nvars;
static void ensure(long id){ if(id>=cap){ long nc=cap?cap:1<<20; while(nc<=id) nc*=2; C=realloc(C,nc*sizeof(Cl)); memset(C+cap,0,(nc-cap)*sizeof(Cl)); cap=nc; } }
static int rd(FILE*f,long*x){ int c; long s=1,v=0; do{c=getc(f); if(c=='c'){while(c!='\n'&&c!=EOF)c=getc(f);} }while(c==' '||c=='\n'||c=='\r'||c=='\t'); if(c==EOF) return 0; if(c=='d') { *x=-0x7fffffff; return 2;} if(c=='-'){s=-1;c=getc(f);} while(c>='0'&&c<='9'){v=v*10+(c-'0');c=getc(f);} *x=s*v; return 1; }
int main(int argc,char**argv){
  FILE*f=fopen(argv[1],"r"); char buf[256]; long nv,nc; int c;
  while((c=getc(f))=='c'){ while(c!='\n') c=getc(f);} ungetc(c,f);
  if(fscanf(f," p cnf %ld %ld",&nv,&nc)!=2){fprintf(stderr,"bad header\n");return 2;}
  nvars=nv; val=calloc(2*nv+3,1); val+=nv+1;
  int *tmp=malloc(sizeof(int)*(nv+5)); long id=0;
  for(long i=1;i<=nc;i++){ int k=0; long x; while(1){ if(!rd(f,&x)){fprintf(stderr,"eof cnf\n");return 2;} if(x==0)break; tmp[k++]=x; } ensure(i); C[i].l=malloc(sizeof(int)*(k?k:1)); memcpy(C[i].l,tmp,sizeof(int)*k); C[i].n=k; }
  fclose(f);
  FILE*p=fopen(argv[2],"r"); long steps=0,dels=0; int *assigned=malloc(sizeof(int)*(nv+5)); int empty_derived=0;
  long *hints=malloc(sizeof(long)*(1<<24)); long lastid=nc;
  while(1){ long x; int r=rd(p,&x); if(!r) break; long cid=x; r=rd(p,&x);
    if(r==2){ /* deletion */ while(1){ rd(p,&x); if(x==0)break; if(x>0&&x<cap&&C[x].l){free(C[x].l);C[x].l=NULL;} } dels++; continue; }
    int k=0; /* x is first literal or 0 */
    while(x!=0){ tmp[k++]=x; rd(p,&x);} 
    long nh=0; while(1){ rd(p,&x); if(x==0)break; if(x<0){fprintf(stderr,"RAT hint at step %ld: rejected (strict RUP)\n",cid);return 1;} hints[nh++]=x; }
    if(cid<=lastid){fprintf(stderr,"non-increasing id %ld\n",cid);return 1;} lastid=cid;
    /* RUP: assign negation of clause, then propagate hints in order */
    int na=0, ok=0;
    for(int i=0;i<k;i++){ int l=tmp[i]; if(val[-l]==1){} if(val[l]==1){ok=1;} if(val[-l]==0){val[-l]=1; val[l]=-1; assigned[na++]=-l;} }
    for(long h=0;h<nh && !ok;h++){ long hid=hints[h]; if(hid<=0||hid>=cap||C[hid].l==NULL){fprintf(stderr,"missing hint %ld at step %ld\n",hid,cid);return 1;}
      Cl*cl=&C[hid]; int unassigned=0, ul=0, sat=0;
      for(int i=0;i<cl->n;i++){ int l=cl->l[i]; if(val[l]==1){sat=1;break;} if(val[l]==0){unassigned++; ul=l;} }
      if(sat){fprintf(stderr,"hint %ld satisfied at step %ld\n",hid,cid);return 1;}
      if(unassigned==0){ ok=1; break; }
      if(unassigned>1){fprintf(stderr,"hint %ld not unit at step %ld\n",hid,cid);return 1;}
      val[ul]=1; val[-ul]=-1; assigned[na++]=ul; }
    for(int i=0;i<na;i++){ int l=assigned[i]; val[l]=0; val[-l]=0; }
    if(!ok){fprintf(stderr,"step %ld: no conflict\n",cid);return 1;}
    ensure(cid); C[cid].l=malloc(sizeof(int)*(k?k:1)); memcpy(C[cid].l,tmp,sizeof(int)*k); C[cid].n=k; steps++;
    if(k==0){ empty_derived=1; }
  }
  printf("steps %ld deletions %ld empty_clause %s\n",steps,dels,empty_derived?"DERIVED":"NOT DERIVED");
  return empty_derived?0:1;
}
