#!/bin/bash
# usage: survey.sh "<pattern list>" starts seed logdir
for p in $1; do python3 fast.py $p --starts $2 --seed $3 --kmax 4 --log $4/survey_$p.jsonl > /dev/null 2>&1; done
