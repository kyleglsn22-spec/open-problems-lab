from clib import *
import collections, itertools
SRC = open((__import__('os').path.dirname(__import__('os').path.abspath(__file__))+'/../../../aprime/conjb_caseA_anneal.py')).read()
SRC = SRC.replace('from ortools.sat.python import cp_model', '').split('def tau_count')[0]
ns={}; exec(SRC,ns)
import inspect
print([k for k in ns if not k.startswith('_')][:20])
E=[(0, 1, 5), (0, 6, 9), (0, 7, 8), (1, 2, 9), (1, 4, 6), (2, 3, 4), (2, 5, 7), (3, 5, 8), (3, 6, 10), (4, 8, 10), (7, 9, 10)]
print('deg',collections.Counter(collections.Counter(v for e in E for v in e).values()))
print('linear',linear(E), 'repo linear', ns['linear'](E) if 'linear' in ns else None)
try: print('repo has_f7_q8', ns['has_f7_q8'](11,E))
except Exception as ex:
    try: print('repo has_f7_q8', ns['has_f7_q8'](E))
    except Exception as ex2: print('err',ex,ex2)
print('tau brute',tau_brute(11,E),'tau bb',tau(E),'rank',rank(E))
# brute: no 4-set transversal
print('4-transversals:',sum(1 for T in itertools.combinations(range(11),4) if all(set(T)&set(e) for e in E)))
# independent F7 brute force: 5 edges on 7 points isomorphic to {012,034,056,135,246}; Q8: 6 edges on 8 pts iso to given
def iso_sub(E,P):
    # brute-force search for copy of pattern P (edge list) in E via backtracking on edges
    S=set(frozenset(e) for e in E); pv=sorted(set(v for e in P for v in e)); V=sorted(set(v for e in E for v in e))
    def bt(i,mp,used):
        if i==len(pv): return True
        for x in V:
            if x in used: continue
            mp[pv[i]]=x
            ok=all(frozenset(mp[a] for a in e) in S for e in P if all(a in mp for a in e))
            if ok and bt(i+1,mp,used|{x}): return True
            del mp[pv[i]]
        return False
    return bt(0,{},set())
F7=[(0,1,2),(0,3,4),(0,5,6),(1,3,5),(2,4,6)]
Q8=[(0,3,5),(0,4,6),(1,4,5),(1,6,7),(2,3,6),(2,5,7)]
print('F7 copy (brute iso):',iso_sub(E,F7),' Q8 copy:',iso_sub(E,Q8))
print('sanity: F7 in fano:',iso_sub(F7+[(1,4,6)],F7), has_f7(F7), 'Q8 in Q8', iso_sub(Q8,Q8), has_q8(Q8))
