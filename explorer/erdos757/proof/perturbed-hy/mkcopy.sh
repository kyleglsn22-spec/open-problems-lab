#!/bin/bash
# usage: mkcopy.sh A B C S   (P = 17000)
set -e
A=$1; B=$2; C=$3; S=$4
cd "$(git rev-parse --show-toplevel)/Lab"
rm -rf HYd && cp -r HenningYeo HYd && cd HYd
sed -i 's/Lab\.HenningYeo\./Lab.HYd./g; s/OpenProblemsLab\.HY\b/OpenProblemsLab.HYd/g' *.lean
head -104 ../HenningYeo/Theorem7.lean | sed 's/Lab\.HenningYeo\./Lab.HYd./g; s/OpenProblemsLab\.HY\b/OpenProblemsLab.HYd/g; s/17 \* T.card ≤ wt E/17000 * T.card ≤ wt E/' | grep -v "Theorem 7\*\*, from Theorem 6" > Theorem7.lean
echo "end OpenProblemsLab.HYd" >> Theorem7.lean
python3 - "$A" "$B" "$C" "$S" <<'PY'
import sys, glob
A,B,C,S = sys.argv[1:5]; P='17000'
def sub(f, old, new):
    s = open(f).read(); assert old in s, (f, old); open(f,'w').write(s.replace(old, new))
sub('Basic.lean', 'def wt (E : Finset (Finset α)) : ℕ := 4 * (verts E).card + 4 * E.card + hE E',
    f'def wt (E : Finset (Finset α)) : ℕ := {A} * (verts E).card + {B} * E.card + {C} * hE E')
sub('Framework.lean', 'IsTransversal E T ∧ 17 * T.card ≤ wt E', f'IsTransversal E T ∧ {P} * T.card ≤ wt E')
sub('Framework.lean', 'IsTransversal E T ∧ 17 * T.card < wt E', f'IsTransversal E T ∧ {P} * T.card + {S} ≤ wt E')
sub('Framework.lean', "(hw : wt E' + 17 * X.card < wt E) : False", f"(hw : wt E' + {P} * X.card + {S} ≤ wt E) : False")
sub('Framework.lean', "(hw : wt E' + 17 * X.card ≤ wt E) : Good E", f"(hw : wt E' + {P} * X.card ≤ wt E) : Good E")
sub('Count.lean', 'wt (del E X) + 4 * R.card + 4 * D.card ≤ 4 * (verts E).card + 4 * E.card + hE (del E X)',
    f'wt (del E X) + {A} * R.card + {B} * D.card ≤ {A} * (verts E).card + {B} * E.card + {C} * hE (del E X)')
sub('Count.lean', '(hineq : 17 * X.card + k < 4 * R.card + 4 * D.card) : False', f'(hineq : {P} * X.card + {C} * k + {S} ≤ {A} * R.card + {B} * D.card) : False')
sub('Count.lean', '(hineq : 17 * X.card + k ≤ 4 * R.card + 4 * D.card) : Good E', f'(hineq : {P} * X.card + {C} * k ≤ {A} * R.card + {B} * D.card) : Good E')
sub('Claim5.lean', '(hineq : 17 * X.card + k ≤ 4 * R.card + 4 * D.card) : False', f'(hineq : {P} * X.card + {C} * k ≤ {A} * R.card + {B} * D.card) : False')
for f in glob.glob('*.lean'):
    s = open(f).read()
    s = s.replace('17 * T.card < wt E', f'{P} * T.card + {S} ≤ wt E')
    s = s.replace("wt E' + 17 < wt E", f"wt E' + {P} + {S} ≤ wt E")
    s = s.replace("wt E' + 17 * k < wt E", f"wt E' + {P} * k + {S} ≤ wt E")
    for X in ['E', '(del E {x})']:
        s = s.replace(f'= 4 * (verts {X}).card + 4 * {X}.card', f'= {A} * (verts {X}).card + {B} * {X}.card')
    s = s.replace('17 * S.card + hE (del E S) ≤', f'{P} * S.card + {C} * hE (del E S) ≤')
    s = s.replace('4 * (verts E \\ verts (del E S)).card + 4 * (hit E S).card', f'{A} * (verts E \\ verts (del E S)).card + {B} * (hit E S).card')
    s = s.replace('h.bad ⟨⟨T, hT, hw.le⟩, fun _ _ => ⟨T, hT, hw⟩⟩', 'h.bad ⟨⟨T, hT, by omega⟩, fun _ _ => ⟨T, hT, hw⟩⟩')
    open(f,'w').write(s)
PY
sed -i 's/^import Lab.HYd.Theorem7$/import Lab.HYd.Theorem7/' Framework.lean
grep -n "17 \*\|4 \* (verts\|< wt" *.lean | grep -v Cubic || true
