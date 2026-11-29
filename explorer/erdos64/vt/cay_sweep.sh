#!/bin/sh
# Sweep the cubic Cayley graph census (Potocnik, graphsym.net: CubicCayUpTo5000.zip, sparse6, orders 4..5000)
# with vtcyc. usage: cay_sweep.sh ZIP WORKER NWORKERS OUTDIR   (orders with (order/2) % NWORKERS == WORKER)
# Writes OUTDIR/summary_WORKER.txt: one line per order with the count of graphs whose first power-of-2 cycle is 4, 8, 16, 32, ...
# Any line with ":N" or ":?" (no cycle found / budget hit) would need attention; none occurred.
ZIP=$1; w=$2; W=$3; OUT=$4; HERE=$(cd "$(dirname "$0")" && pwd)
mkdir -p "$OUT"; [ -x "$HERE/vtcyc" ] || cc -O2 -o "$HERE/vtcyc" "$HERE/vtcyc.c"
for f in $(unzip -Z1 "$ZIP" | grep -v MACOSX | grep '\.s6$' | sort -t_ -k2 -n); do
  n=$(echo "$f" | sed 's/.*_//; s/\.s6//')
  [ $(( n / 2 % W )) -eq "$w" ] || continue
  unzip -p "$ZIP" "$f" | "$HERE/vtcyc" -s6 -b 300000000 | awk -v n="$n" '{split($NF,a,":"); c[$NF]++; t++} END {s=n" total="t; for (k in c) s=s" "k"="c[k]; print s}' >> "$OUT/summary_$w.txt"
done
