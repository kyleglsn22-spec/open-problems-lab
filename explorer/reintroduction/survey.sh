#!/bin/bash
# usage: survey.sh SEED N  -> runs every pattern x removed species, 4 at a time
cd "$(dirname "$0")"
mkdir -p logs
SEED=$1; N=$2
pats="tri00 tri01 tri02 tri03 tri04 tri05 tri06 tri07 tri08 tri09 tri10 tri11 tri12 tri13 tri14 tri15 path_C_eats path_C_eaten path_M_eats path_M_eaten"
for p in $pats; do for k in 0 1 2; do echo "$p $k"; done; done | xargs -P 4 -n 2 sh -c 'python3 lv3reintro.py run --pattern $0 --k $1 --seed '$SEED' --n '$N' --log logs/survey_s'$SEED'_$0_k$1.jsonl'
