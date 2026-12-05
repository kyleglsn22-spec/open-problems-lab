# usage: cells.sh nmax maxslack Dmax mindeg
for n in $(seq 3 $1); do for m in $(seq 1 $((n*$3/3))); do
  w=$((4*n+3*m)); T=$(( (w-$2+14)/15 ))
  [ $T -lt 1 ] && continue
  G=nauty-genbg; [ $((n+m)) -gt 32 ] && G=nauty-genbgL
  r=$($G -cq -d$4:3 -D$3:3 -Z1 $n $m 2>/dev/null | ../tight_tau $n $m $T 2>/dev/null | python3 ../tight_filter.py $n | grep KTIGHT)
  [ -n "$r" ] && echo "## n=$n m=$m T=$T" && echo "$r"
done; done
