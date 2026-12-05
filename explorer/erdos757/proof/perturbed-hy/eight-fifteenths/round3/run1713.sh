#!/bin/bash
# worker w of 4: slices w, w+4, ... of 2000
w=$1
for ((i=w;i<2000;i+=4)); do
  [ -f r1713/$i.done ] && continue
  nauty-genbg -cq -d1:3 -D3:3 -Z1 17 13 $i/2000 | ../tight_tau 17 13 7 2>/dev/null | python3 ../tight_filter.py 17 | grep KTIGHT > r1713/$i.out
  touch r1713/$i.done
done
