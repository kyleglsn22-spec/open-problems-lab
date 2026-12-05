# all connected linear F7-free with m <= n-2 ; output n m edges
for n in $(seq 3 $1); do for m in $(seq 1 $((n-2))); do
  [ $((2*m+1)) -lt $n ] && continue
  nauty-genbg -cq -d1:3 -D$m:3 -Z1 $n $m 2>/dev/null | ./tf $n $m 1 2>/dev/null | python3 post11.py $n | sed "s/^/$n $m /"
done; echo "done $n" >&2; done
