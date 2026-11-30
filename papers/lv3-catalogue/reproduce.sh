#!/usr/bin/env bash
# Re-runs every certificate cited in the paper (Table 1 and Table 2).
# Needs: pip install python-flint mpmath (and numpy scipy for the four-species certificate)
# Usage (from the repository root): bash papers/lv3-catalogue/reproduce.sh
# Prints one line per certificate: name, "certified" flag, L_k enclosure, seconds.
set -u
cd "$(dirname "$0")/../../explorer/lv3-limit-cycles"
while read -r name rad prec; do
  [ -z "$name" ] && continue
  t0=$(date +%s.%N)
  out=$(python3 cert.py "certs/$name.json" --rad "$rad" --prec "$prec" 2>&1)
  t1=$(date +%s.%N)
  ok=$(printf '%s' "$out" | grep -o '"certified": [a-z]*' | head -1)
  lk=$(printf '%s' "$out" | grep -o '"Lk": "[^"]*"' | head -1)
  printf '%-28s rad=%-3s prec=%-5s %-20s %s  %.1fs\n' "$name" "$rad" "$prec" "$ok" "$lk" "$(echo "$t1 - $t0" | bc)"
done <<'LIST'
wsd2611_order5 30 500
wsd2611_order6 40 800
wsd2611_order7 50 900
wsd2611_order8 60 1000
tri10_order8 40 1100
tri02_order8 50 1100
tri03_order8 40 900
tri04_order8 50 1100
tri11_order7 40 900
tri13_order8 45 1000
tri05_order6 30 600
tri07_order7 40 900
tri07_order6_mild 35 700
tri12_order7 45 1000
tri06_order6 45 1000
tri14_order5 30 600
tri08_order5 30 600
tri15_order3 25 400
omnivory_order3 25 400
omnivory_noself23_order3 25 400
path_M_eaten_order6 35 700
path_C_eats_order5 30 600
path_C_eats_order5_mild 40 900
path_M_eats_order5 30 600
witness/path_C_eaten_order1 25 400
path_C_eaten_order4 30 600
LIST
# Four-species certificate (Section "Beyond three species"), about 20 s.
cd ../lv4-limit-cycles
t0=$(date +%s.%N)
out=$(python3 cert4.py certs/tri02_top_order9.json --rad 40 --prec 1000 2>&1)
t1=$(date +%s.%N)
ok=$(printf '%s' "$out" | grep -o '"certified": [a-z]*' | head -1)
lk=$(printf '%s' "$out" | grep -o '"Lk": "[^"]*"' | head -1)
printf '%-28s rad=%-3s prec=%-5s %-20s %s  %.1fs\n' "lv4/tri02_top_order9" 40 1000 "$ok" "$lk" "$(echo "$t1 - $t0" | bc)"
