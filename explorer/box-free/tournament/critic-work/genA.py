# Conjecture A instance generator. usage: genA.py R mode out.cnf   mode: 'none' | 'c1' | 'c0' (constant cell (16,0) of colour 1/0)
import sys, itertools
R=int(sys.argv[1]); mode=sys.argv[2]; out=sys.argv[3]; extra=sys.argv[4:] 
MUL=[[0,0,0,0],[0,1,2,3],[0,2,3,1],[0,3,1,2]]
C=20
AG=[[0]*20 for _ in range(16)]
for x in range(4):
    for y in range(4):
        r=4*x+y
        for m in range(4):
            c=y^MUL[m][x]; AG[r][4*m+c]=1     # line y = m x + c
        AG[r][16+x]=1
assert all(sum(r)==5 for r in AG) and all(sum(c)==4 for c in zip(*AG))
nv=0; cl=[]
def new():
    global nv; nv+=1; return nv
a=[[[new() for c in range(C)] for r in range(R)] for s in range(3)]
slots=[(s,t,g) for (s,t) in ((0,1),(0,2),(1,2)) for g in (1,0)]
e={}
for (s,t,g) in slots:
    for r in range(R):
        for c in range(C):
            v=new(); e[s,t,g,r,c]=v
            ls=a[s][r][c] if g else -a[s][r][c]; lt=a[t][r][c] if g else -a[t][r][c]
            cl+= [[-v,ls],[-v,lt],[v,-ls,-lt]]
for (s,t,g) in slots:
    for r in range(R):
        for r2 in range(r+1,R):
            for c in range(C):
                for c2 in range(c+1,C):
                    cl.append([-e[s,t,g,r,c],-e[s,t,g,r,c2],-e[s,t,g,r2,c],-e[s,t,g,r2,c2]])
def exactly(xs,k):
    n=len(xs); s=[[None]*(k+2) for _ in range(n+1)]
    for i in range(1,n+1):
        for j in range(1,k+2):
            if j>i: continue
            s[i][j]=new()
    def S(i,j):
        if j==0: return 'T'
        if j>i: return 'F'
        return s[i][j]
    def add(c):
        c2=[]
        for l in c:
            if l=='T' : return
            if l=='F' : continue
            if l==('nT'): continue
            if l==('nF'): return
            c2.append(l)
        cl.append(c2)
    def neg(l): return 'nT' if l=='T' else 'nF' if l=='F' else -l
    for i in range(1,n+1):
        x=xs[i-1]
        for j in range(1,min(i,k+1)+1):
            # s[i][j] <-> s[i-1][j] or (x and s[i-1][j-1])
            A=S(i-1,j); B=S(i-1,j-1); me=s[i][j]
            add([neg(A),me]); add([-x,neg(B),me]); add([-me,A,x]); add([-me,A,B])
    cl.append([s[n][k]]); 
    if k+1<=n: cl.append([-s[n][k+1]])
for r in range(16):
    for c in range(C):
        cl.append([e[0,1,1,r,c]] if AG[r][c] else [-e[0,1,1,r,c]])
for (s,t,g) in slots:
    for r in range(16): exactly([e[s,t,g,r,c] for c in range(C)],5)
    for c in range(C): exactly([e[s,t,g,r,c] for r in range(16)],4)
if 'w10' in extra:
    for s in range(3):
        for r in range(16): exactly([a[s][r][c] for c in range(C)],10)
if 'join' in extra:
    for (s_,t_,g_) in slots:
        for r in range(16):
            for r2 in range(r+1,16):
                zs=[]
                for c in range(C):
                    z=new(); zs.append(z); cl.append([-z,e[s_,t_,g_,r,c]]); cl.append([-z,e[s_,t_,g_,r2,c]])
                cl.append(zs)
if mode=='c1': cl+=[[a[s][16][0]] for s in range(3)]
if mode=='c0': cl+=[[-a[s][16][0]] for s in range(3)]
if mode.startswith('any'):   # some constant cell in row 16, any column
    zs=[]
    for c in range(C):
        z1=new(); z0=new(); zs+=[z1,z0]
        for s in range(3): cl.append([-z1,a[s][16][c]]); cl.append([-z0,-a[s][16][c]])
    cl.append(zs)
open(out,'w').write('p cnf %d %d\n'%(nv,len(cl))+''.join(' '.join(map(str,c))+' 0\n' for c in cl))
print('vars',nv,'clauses',len(cl))
