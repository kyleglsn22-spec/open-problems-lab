"""ATOM3 section 13.8: in every slack-1 Q8-free class of the cell (19,16,8), find the 12-point sets K with 10 edges
inside and tau(K) = 5 (tight, slack 1), and test whether the other 7 points cover every edge that meets them with
tau(M) - 5 = 3 of their own points (difference 0 in the log line)."""
import gzip, itertools, collections, os, sys, time
comb=itertools.combinations
def load(path):
    for l in gzip.open(path, 'rt'):
        if not l.startswith('CLASS'): continue
        a = l.replace('(', '').replace(')', '').replace(',', '').split()
        n, m, t = map(int, a[1:4])
        yield n, m, t, a[6], [tuple(map(int, x.split('.'))) for x in a if x.count('.') == 2]
def bits(c): return sum(1<<u for u in c)
def tau(masks,allowed):
    pts=[u for u in range(24) if allowed>>u&1]
    def has(k):
        def rec(S,size):
            for mm in masks:
                if not mm&S:
                    if size==k: return False
                    m2=mm&allowed
                    while m2:
                        b=m2&-m2; m2^=b
                        if rec(S|b,size+1): return True
                    return False
            return True
        return rec(0,0)
    k=0
    while not has(k):
        k+=1
        if k>12: return 99
    return k
st=collections.Counter(); t0=time.time(); ex=[]
for n,m,t,q8,E in load(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'tight', 'results', 'near_tight_classes.log.gz')):
    if n!=19 or 3*n+m-9*t!=1 or q8!='-': continue
    st['classes']+=1; masks=[bits(e) for e in E]; full=(1<<n)-1; found=False
    for Kc in comb(range(n),12):
        K=bits(Kc); inK=[mm for mm in masks if mm&K==mm]
        if len(inK)!=10: continue
        tk=tau(inK,K)
        if tk!=5: st[('tight 12-set with tau',tk)]+=1; continue
        found=True
        R=full&~K; meet=[mm for mm in masks if mm&R]
        tr=tau(meet,R)
        st[('tight slack-1 12-set: tau_R(rest) - (tau(M)-5)',tr-(t-5))]+=1
        if tr>t-5 and len(ex)<3: ex.append((E,Kc))
    st['classes with a tight slack-1 12-set' if found else 'classes without']+=1
for k in sorted(st,key=str): print(k,st[k])
print('non-self-covering examples:',ex)
