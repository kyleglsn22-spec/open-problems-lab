# usage: cells11.sh nmin nmax maxslack   (connected, weight 3n+2m+1, divisor 11)
for n in $(seq $1 $2); do mmax=$((n*(n-1)/6)); for m in $(seq 1 $mmax); do
  w=$((3*n+2*m+1)); T=$(( (w-$3+10)/11 ))
  [ $T -lt 1 ] && continue
  [ $T -gt $m ] && continue
  G=nauty-genbg; [ $((n+m)) -gt 32 ] && G=nauty-genbgL
  r=$(timeout 3000 $G -cq -d1:3 -D$m:3 -Z1 $n $m 2>/dev/null | ./tf $n $m $T 2>/dev/null | python3 post11.py $n)
  [ -n "$r" ] && echo "## n=$n m=$m T=$T" && echo "$r"
done; echo "done n=$n"; done
