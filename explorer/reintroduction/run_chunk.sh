#!/bin/bash
# One helper chunk: one food-web pattern, one sampling mode, all three choices of removed species, one core.
# usage: bash run_chunk.sh PATTERN MODE SEED N       MODE = std | weak
# Resumable: rerun the same command and it only does the missing models.  Each removed species gets at most
# 20 minutes per run; if a CHUNK line says fewer than N of N, run the command again.
set -e
cd "$(dirname "$0")"
mkdir -p logs
P=$1; MODE=$2; SEED=$3; N=$4
FLAG=""; [ "$MODE" = weak ] && FLAG="--weak"
python3 lv3reintro.py selftest
for K in 0 1 2; do
  LOG=logs/chunk_${MODE}_s${SEED}_${P}_k${K}.jsonl
  python3 lv3reintro.py run --pattern $P --k $K --seed $SEED --n $N $FLAG --max-sec 1200 --log $LOG 2>/dev/null
  DONE=$(python3 -c "import json;print(len({json.loads(l)['idx'] for l in open('$LOG')}))")
  HITS=$(grep -c '"hit_second_window": true\|"hit_RAR": true' $LOG || true)
  echo "CHUNK $P $MODE seed=$SEED k=$K: $DONE of $N models, verified hits: $HITS"
done
