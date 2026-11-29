exec(open('combo.py').read().split('G1=gadget')[0])
G1=gadget(4,4,6); x=50
base=G1+[frozenset({1,90,91}),frozenset({2,92,93})]
far={0,1,2,90,91,92,93}|set(range(200,260))
G2=gadget(4,4,6,20)  # pendant whose leaf 27 = p, sits in x-edge {x,27,61}
E=base+G2+[frozenset({21,94,95}),frozenset({22,96,97}),frozenset({7,x,11}),frozenset({x,27,61}),frozenset({x,62,63}),
  frozenset({11,208,209}),frozenset({11,210,211}),frozenset({61,202,203}),frozenset({62,204,205}),frozenset({63,206,207})]
keep=far|{20,21,22,94,95,96,97,11,61,62,63}
print('pendant at p',best_del(E,keep,[3,4,5,6,8,9,x,23,24,25,26,28,29,11],7))
G2=gadget(0,1,2,20)
E=base+G2+[frozenset({7,x,11}),frozenset({x,27,61}),frozenset({x,62,63}),
  frozenset({11,208,209}),frozenset({11,210,211}),frozenset({61,202,203}),frozenset({62,204,205}),frozenset({63,206,207})]
keep=far|{11,61,62,63}
print('H10 comp at p',best_del(E,keep,[3,4,5,6,8,9,x,11]+list(range(20,30)),7))
