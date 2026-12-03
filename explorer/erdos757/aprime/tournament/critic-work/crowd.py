import ast, random, collections, itertools
from slice import delta
F=(__import__('os').path.dirname(__import__('os').path.abspath(__file__))+'/../../../aprime/results/casea/')
rng=random.Random(3)
for fn,n in (('circ38_rand_s31.txt',38),('circ20_extremal.txt',20)):
    L=[[tuple(e) for e in ast.literal_eval(l.strip())] for l in open(F+fn) if l.startswith('((')][:10]
    k=(n-2)//9
    for j in (0,1,2,3):
        h=k+1+2*j; tot=collections.Counter(); N=0
        for E in L:
            deg=collections.Counter(v for e in E for v in e)
            nb=collections.defaultdict(set)
            for e in E:
                for a in e: nb[a]|=set(e)-{a}
            D3=[v for v in range(n) if deg[v]==3]
            for _ in range(60):
                # random label rule: random order, take first h compatible
                order=D3[:]; rng.shuffle(order); I=[]
                for v in order:
                    if len(I)==h: break
                    if not nb[v]&set(I): I.append(v)
                if len(I)<h: continue
                Is=set(I); R=[e for e in E if not Is&set(e)]
                # crowded single R-edges: sigma = incidences with other R-edges <=2 ; greedy point-disjoint count
                crowded=[]
                for e in R:
                    sigma=sum(1 for f in R if f!=e and set(f)&set(e))
                    if sigma<=2: crowded.append(e)
                used=set(); c=0
                for e in crowded:
                    if not used&set(e): used|=set(e); c+=1
                d=delta(E,Is) if len(R)<=22 else -1
                tot['crowd1']+=c; tot['delta']+=max(d,0); tot['bad']+= (d>2*j); N+=1
        print(fn,'n',n,'h=k+1+2j, j =',j,'samples',N,'mean #disjoint crowded single R-edges %.2f'%(tot['crowd1']/N),'budget 2j =',2*j,'mean true delta %.2f'%(tot['delta']/N),'P(delta>2j) %.3f'%(tot['bad']/N))
