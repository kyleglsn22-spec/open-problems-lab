// minimal CDCL (2-watched literals, 1UIP, VSIDS with heap-less linear bump + order via activity heap, Luby restarts, phase saving, learnt clause reduction)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
typedef struct { int size; int learnt; float act; int lits[]; } Clause;
static int nV; static Clause **cls; static int nC=0,capC=0;
typedef struct { int *d; int n,cap; } Vec;
static Vec *watch; // per literal index: clause ids
static signed char *val; static int *level,*reason,*trail,*tlim; static int nT=0,nL=0,qh=0;
static double *act; static double vinc=1.0; static signed char *phase; static int *heap,*hpos,hn=0; static char *seen;
static inline int L2I(int l){ return l>0? 2*l : 2*(-l)+1; }
static inline int litval(int l){ int v=val[l>0?l:-l]; return l>0? v : -v; }
static void vpush(Vec*v,int x){ if(v->n==v->cap){v->cap=v->cap?2*v->cap:4; v->d=realloc(v->d,sizeof(int)*v->cap);} v->d[v->n++]=x; }
static void hup(int i){ int x=heap[i]; while(i>0){int p=(i-1)/2; if(act[heap[p]]>=act[x]) break; heap[i]=heap[p]; hpos[heap[i]]=i; i=p;} heap[i]=x; hpos[x]=i; }
static void hdown(int i){ int x=heap[i]; for(;;){int c=2*i+1; if(c>=hn) break; if(c+1<hn&&act[heap[c+1]]>act[heap[c]]) c++; if(act[heap[c]]<=act[x]) break; heap[i]=heap[c]; hpos[heap[i]]=i; i=c;} heap[i]=x; hpos[x]=i; }
static void hins(int v){ if(hpos[v]>=0) return; heap[hn]=v; hpos[v]=hn; hn++; hup(hn-1); }
static int hpop(){ int x=heap[0]; hn--; hpos[x]=-1; if(hn>0){ heap[0]=heap[hn]; hpos[heap[0]]=0; hdown(0);} return x; }
static void bump(int v){ act[v]+=vinc; if(act[v]>1e100){ for(int i=1;i<=nV;i++) act[i]*=1e-100; vinc*=1e-100; } if(hpos[v]>=0) hup(hpos[v]); }
static int addclause(int *lits,int n,int learnt){ Clause*c=malloc(sizeof(Clause)+sizeof(int)*n); c->size=n;c->learnt=learnt;c->act=0; memcpy(c->lits,lits,sizeof(int)*n);
  if(nC==capC){capC=capC?2*capC:1024; cls=realloc(cls,sizeof(Clause*)*capC);} cls[nC]=c; if(n>=2){ vpush(&watch[L2I(lits[0])],nC); vpush(&watch[L2I(lits[1])],nC);} return nC++; }
static void enq(int l,int r){ int v=l>0?l:-l; val[v]=l>0?1:-1; level[v]=nL; reason[v]=r; trail[nT++]=l; }
static int propagate(){ // returns conflicting clause id or -1
  while(qh<nT){ int p=trail[qh++]; int fl=-p; Vec*w=&watch[L2I(fl)]; int j=0;
    for(int i=0;i<w->n;i++){ int ci=w->d[i]; Clause*c=cls[ci]; if(!c){continue;}
      if(c->lits[0]==fl){ c->lits[0]=c->lits[1]; c->lits[1]=fl; }
      if(litval(c->lits[0])==1){ w->d[j++]=ci; continue; }
      int found=0; for(int k=2;k<c->size;k++) if(litval(c->lits[k])!=-1){ int t=c->lits[1]; c->lits[1]=c->lits[k]; c->lits[k]=t; vpush(&watch[L2I(c->lits[1])],ci); found=1; break; }
      if(found) continue;
      w->d[j++]=ci;
      if(litval(c->lits[0])==-1){ for(i++;i<w->n;i++) w->d[j++]=w->d[i]; w->n=j; qh=nT; return ci; }
      enq(c->lits[0],ci);
    }
    w->n=j; }
  return -1; }
static void backtrack(int lv){ if(nL<=lv) return; for(int i=nT-1;i>=tlim[lv];i--){ int v=abs(trail[i]); phase[v]=val[v]; val[v]=0; hins(v);} nT=tlim[lv]; qh=nT; nL=lv; }
static int luby(int i){ int k; for(k=1;(1<<k)-1<i;k++); while((1<<k)-1!=i){ i=i-(1<<(k-1))+1; for(k=1;(1<<k)-1<i;k++);} return 1<<(k-1); }
static int cmpact(const void*a,const void*b){ float x=cls[*(int*)a]->act,y=cls[*(int*)b]->act; return x<y?-1:x>y; }
int main(int argc,char**argv){ FILE*f=fopen(argv[1],"r"); double tlimit=argc>2?atof(argv[2]):540; int m; char buf[256];
  while(fgets(buf,256,f)){ if(buf[0]=='p'){ sscanf(buf,"p cnf %d %d",&nV,&m); break; } }
  watch=calloc(2*nV+2,sizeof(Vec)); val=calloc(nV+1,1); level=calloc(nV+1,sizeof(int)); reason=calloc(nV+1,sizeof(int)); trail=calloc(nV+1,sizeof(int)); tlim=calloc(nV+2,sizeof(int));
  act=calloc(nV+1,sizeof(double)); phase=calloc(nV+1,1); heap=calloc(nV+1,sizeof(int)); hpos=calloc(nV+1,sizeof(int)); seen=calloc(nV+1,1);
  for(int i=1;i<=nV;i++){ hpos[i]=-1; phase[i]=-1; }
  int *tmp=malloc(sizeof(int)*(nV+10)); int n=0,x; int *units=malloc(sizeof(int)*4000000); int nu=0; int norig;
  while(fscanf(f,"%d",&x)==1){ if(x==0){ if(n==0){printf("UNSAT (empty clause)\n");return 0;} if(n==1) units[nu++]=tmp[0]; else addclause(tmp,n,0); n=0; } else tmp[n++]=x; }
  norig=nC;
  for(int i=1;i<=nV;i++) hins(i);
  for(int i=0;i<nu;i++){ int l=units[i]; if(litval(l)==-1){printf("UNSAT\n");return 0;} if(litval(l)==0) enq(l,-1); }
  if(propagate()>=0){printf("UNSAT\n");return 0;}
  long long conflicts=0,decisions=0; int restart=1; long long nextRestart=100*luby(restart); long long sinceRestart=0; int nlearnt=0; long long maxlearnt=norig/3+5000; clock_t t0=clock(); float cinc=1;
  int *learnt=malloc(sizeof(int)*(nV+1));
  for(;;){ int confl=propagate();
    if(confl>=0){ conflicts++; sinceRestart++; if(nL==0){ printf("UNSAT conflicts %lld time %.1f\n",conflicts,(double)(clock()-t0)/CLOCKS_PER_SEC); return 0; }
      // analyze
      int nl=1, cnt=0, p=0, idx=nT-1; int ci=confl;
      do{ Clause*c=cls[ci]; if(c->learnt){ c->act+=cinc; }
        for(int k=(p==0?0:1);k<c->size;k++){ int q=c->lits[k]; int v=abs(q); if(!seen[v]&&level[v]>0){ seen[v]=1; bump(v); if(level[v]>=nL) cnt++; else learnt[nl++]=q; } }
        while(!seen[abs(trail[idx])]) idx--; p=trail[idx]; idx--; ci=reason[abs(p)]; seen[abs(p)]=0; cnt--;
        if(cnt>0 && ci>=0){ Clause*c2=cls[ci]; if(c2->lits[0]!=p){ // ensure lits[0]==p
            for(int k=1;k<c2->size;k++) if(c2->lits[k]==p){ c2->lits[k]=c2->lits[0]; c2->lits[0]=p; break; } } }
      }while(cnt>0);
      learnt[0]=-p; int bl=0, bi=1; for(int k=1;k<nl;k++){ if(level[abs(learnt[k])]>bl){bl=level[abs(learnt[k])];bi=k;} }
      for(int k=1;k<nl;k++) seen[abs(learnt[k])]=0;
      if(nl>1){ int t=learnt[1]; learnt[1]=learnt[bi]; learnt[bi]=t; }
      backtrack(bl);
      if(nl==1){ enq(learnt[0],-1); } else { int id=addclause(learnt,nl,1); nlearnt++; cls[id]->act=cinc; enq(learnt[0],id); }
      vinc*=1.0/0.95; cinc*=1.001f; if(cinc>1e20f){ for(int i=norig;i<nC;i++) if(cls[i]) cls[i]->act*=1e-20f; cinc*=1e-20f; }
      if((conflicts&4095)==0 && (double)(clock()-t0)/CLOCKS_PER_SEC>tlimit){ printf("TIMEOUT conflicts %lld\n",conflicts); return 0; }
    } else {
      if(sinceRestart>=nextRestart){ sinceRestart=0; restart++; nextRestart=100*luby(restart); backtrack(0);
        if(nlearnt>maxlearnt){ // reduce: remove half of learnt clauses with low activity, not reasons, size>2
          int *ids=malloc(sizeof(int)*nlearnt); int k=0; for(int i=norig;i<nC;i++) if(cls[i]&&cls[i]->size>2) ids[k++]=i;
          qsort(ids,k,sizeof(int),cmpact); int rm=k/2; 
          for(int i=0;i<rm;i++){ free(cls[ids[i]]); cls[ids[i]]=NULL; nlearnt--; }
          free(ids);
          for(int l=2;l<2*nV+2;l++){ Vec*w=&watch[l]; int j=0; for(int i=0;i<w->n;i++) if(cls[w->d[i]]) w->d[j++]=w->d[i]; w->n=j; }
          maxlearnt=maxlearnt*11/10; }
        continue; }
      int v=0; while(hn>0){ int u=hpop(); if(val[u]==0){v=u;break;} }
      if(!v){ printf("SAT conflicts %lld time %.1f\nv",conflicts,(double)(clock()-t0)/CLOCKS_PER_SEC); for(int i=1;i<=nV;i++) printf(" %d",val[i]>0?i:-i); printf(" 0\n"); return 0; }
      decisions++; tlim[nL]=nT; nL++; enq(phase[v]>0?v:-v,-1);
    } } }
