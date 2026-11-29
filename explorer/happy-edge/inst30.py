import sys
names=['u']+[f'a{i}' for i in range(1,8)]+[f'b{i}' for i in range(1,8)]+['v']+[f'c{i}' for i in range(1,8)]+[f'd{i}' for i in range(1,8)]
ix={s:i for i,s in enumerate(names)}
def E(s): return [tuple(ix[x] for x in e.split('-')) for e in s.split()]
happy=E('u-v a2-a3 a4-a5 a6-a7 b2-b3 b4-b5 b6-b7 c1-c2 c3-c4 c5-c6 d1-d2 d3-d4 d5-d6')
TI=happy+E('u-a3 a3-a6 a4-a6 u-a1 u-b3 b3-b6 b4-b6 u-b1 v-d3 v-d2 v-c3 v-c2 c4-c6 c4-c7 d4-d6 d4-d7')
TF=happy+E('a2-a4 a1-a4 a5-a7 a5-v b2-b4 b1-b4 b5-b7 b5-v u-d7 d1-d4 u-c7 c1-c4 u-c5 c1-c5 u-d5 d1-d5')
assert len(TI)==29 and len(TF)==29
L=int(sys.argv[1]); mode=int(sys.argv[2])
print(30,L,mode)
for a,b in TI: print(a,b)
for a,b in TF: print(a,b)
