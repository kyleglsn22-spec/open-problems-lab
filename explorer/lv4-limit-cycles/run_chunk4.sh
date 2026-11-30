#!/usr/bin/env bash
# Usage: bash run_chunk4.sh <base> <role> <seed> [starts]
#   base: a 3-species cert name in ../lv3-limit-cycles/certs (e.g. tri02_order8) or random:<pattern> (e.g. random:tri02)
#   role: what the 4th species does to the 3-species module (see ROLES below)
# Climbs to order 16 at most (--kmax 16; before 2026-11-30 the cap was 12, so a seed-1 result of exactly 12 means ">= 12, capped").
# One core. Stops beginning new starts after 4800 s (so a chunk ends within about 1.5 h). Resumable: rerun the
# same command and finished starts are skipped. Output: logs/chunk_<base>_<role>_s<seed>.jsonl
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p logs
base=$1; role=$2; seed=$3; starts=${4:-30}
case $role in
  top)   row="-,-,-"; col="+,+,+" ;;   # top predator eating all three
  top1)  row="-,0,0"; col="+,0,0" ;;   # specialist predator eating species 1 only
  top3)  row="0,0,-"; col="0,0,+" ;;   # specialist predator eating species 3 only
  prey)  row="+,+,+"; col="-,-,-" ;;   # shared basal resource eaten by all three
  comp)  row="+,+,+"; col="+,+,+" ;;   # a competitor of all three
  mut)   row="-,-,-"; col="-,-,-" ;;   # a mutualist of all three (e.g. a pollinator)
  *) echo "unknown role $role"; exit 2 ;;
esac
if [[ $base == random:* ]]; then src=$base; tag=${base#random:}_rand; else src=../lv3-limit-cycles/certs/$base.json; tag=$base; fi
python3 search4.py selftest | tail -1
python3 search4.py "$src" --row="$row" --col="$col" --seed "$seed" --starts "$starts" --kmax 16 --prec 700 --eps 0.001 \
  --time-limit 4800 --tag "${tag}_${role}" --log "logs/chunk_${tag}_${role}_s${seed}.jsonl"
python3 - "logs/chunk_${tag}_${role}_s${seed}.jsonl" <<'PY'
import json, sys
import os
recs = [json.loads(l) for l in open(sys.argv[1]) if l.strip()] if os.path.exists(sys.argv[1]) else []
fin = [r for r in recs if r.get('final')]
best = max([r.get('order', 0) for r in recs] + [0])
print('SUMMARY starts finished:', len(fin), ' best order:', best, ' HIT (order >= 14)' if best >= 14 else (' (order 10 to 13: report it in the PR, the maintainer certifies it)' if best >= 10 else ''))
PY
