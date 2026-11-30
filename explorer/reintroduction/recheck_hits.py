"""Re-verify stored hits with the current scanner (tight tolerances, absorbing floors 1e-12 and 1e-6).
usage: python3 recheck_hits.py logs/<file>.jsonl     (records must carry 'model' and 'Ts')"""
import json, re, sys
import lv3reintro as L

def runs(s): return re.sub(r'(.)\1+', r'\1', ''.join(s))

for fn in sys.argv[1:]:
    for line in open(fn):
        d = json.loads(line)
        if 'model' not in d: continue
        s1, s2 = L.verify(d['model'], d['Ts'], None)
        sw1, rar1 = L.is_hit(s1); sw2, rar2 = L.is_hit(s2)
        print(json.dumps({'version': L.VERSION, 'pattern': d['model']['pattern'], 'k': d['model']['k'], 'idx': d['idx'],
                          'floor_1e-12': runs(s1), 'floor_1e-6': runs(s2),
                          'second_window_both': sw1 and sw2, 'second_window_1e-12': sw1}))
