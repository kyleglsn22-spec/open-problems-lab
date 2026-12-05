while read n m t phi; do
  G=nauty-genbg; [ $((n+m)) -gt 32 ] && G=nauty-genbgL
  $G -cq -d1:3 -D3:3 -Z1 $n $m 2>/dev/null | ./tf $n $m $t 2>/dev/null | python3 post11.py $n | sed "s/^/$n $m /" > K_${n}_${m}.txt
  echo "$n $m $t $phi: $(wc -l < K_${n}_${m}.txt)"
done
