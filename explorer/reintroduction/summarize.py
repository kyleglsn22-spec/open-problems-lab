"""Summarize lv3reintro logs: outcome-sequence shapes per pattern/removed species, hits, formula error."""
import json, glob, sys, re, collections
files = sys.argv[1:] or glob.glob('logs/*.jsonl')
shape = collections.Counter(); per = collections.defaultdict(collections.Counter); hits = []; errs = []
for fn in files:
    m = re.search(r'_(tri\d\d|path_\w+?|omnivory)_k(\d)', fn)
    key = (m.group(1), int(m.group(2))) if m else (fn, -1)
    for line in open(fn):
        d = json.loads(line)
        if d.get('skip') or 'seq' not in d: per[key]['skip'] += 1; continue
        s = re.sub(r'(.)\1+', r'\1', d['seq'])  # collapse runs: RRRAAFF -> RAF
        shape[s] += 1; per[key][s] += 1
        if d.get('hit_second_window') or d.get('hit_RAR'):
            hits.append((key, d['idx'], d.get('seq_verify')))
        if d.get('T_last_success') and d.get('T_formula') and s in ('RF',):
            errs.append((d['T_formula'] - 0.5 * (d['T_last_success'] + d['T_first_fail'])) / d['T0'])
print('shapes:', shape.most_common())
print('hits:', len(hits))
for h in hits[:40]: print('  ', h)
if errs:
    errs.sort(); n = len(errs)
    print('old formula error / T0 on RF cases: median %.3f, 10%% %.3f, 90%% %.3f (n=%d)' % (errs[n//2], errs[n//10], errs[9*n//10], n))
