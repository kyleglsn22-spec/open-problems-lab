from clib import *
Z9=parse("(0,6,7) (1,10,11) (2,8,9) (6,8,10) (6,9,11) (7,8,11) (7,9,10) (0,1,2)")
pts=sorted(set(v for e in Z9 for v in e)); print(len(pts),len(Z9))
re={v:i for i,v in enumerate(pts)}; E=[tuple(re[v] for v in e) for e in Z9]
print('linear',linear(E),'f7',has_f7(E),'q8',has_q8(E),'circuit',is_circuit(E),'rank',rank(E))
print('tau',tau(E),tau_brute(9,E))
import collections; print(collections.Counter(v for e in E for v in e))
# triple cover
doors=[re[0],re[1],re[2]]
E3=[tuple(v+9*c for v in e) for c in range(3) for e in E if set(e)!=set(doors)]
E3+= [(d,d+9,d+18) for d in doors]
# NB packet says "three disjoint copies of Z and add door edges": for 9-pt circuit the doors are co-edged (0,1,2). Try both.
E3b=[tuple(v+9*c for v in e) for c in range(3) for e in E]+[(d,d+9,d+18) for d in doors]
for X in (E3,E3b):
    print(len(X),'linear',linear(X),'f7',has_f7(X),'q8',has_q8(X),'tau',tau(X),'deg',sorted(collections.Counter(v for e in X for v in e).values())[::26],'rank',rank(X))
