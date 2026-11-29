#!/bin/bash
# Helper chunk: one pattern, four seeds in parallel (4 cores), resumable.
# usage: bash run_chunk.sh <pattern> <first_seed> [starts_per_seed=4]
set -u
P=$1; S0=$2; N=${3:-4}
cd "$(dirname "$0")"
mkdir -p logs
for S in $(seq $S0 $((S0+3))); do
  timeout 5400 python3 search.py "$P" --starts "$N" --seed "$S" --dps 40 --kmax 8 \
      --log "logs/${P}_s${S}.jsonl" > /dev/null 2>&1 &
done
wait
for S in $(seq $S0 $((S0+3))); do
  f="logs/${P}_s${S}.jsonl"; n=$(wc -l < "$f" 2>/dev/null || echo 0)
  best=$(python3 -c "import json;print(max([json.loads(l)['order'] for l in open('$f')] or [0]))" 2>/dev/null || echo 0)
  echo "CHUNK $P seed $S: $n of $N starts done, best order $best"
done
