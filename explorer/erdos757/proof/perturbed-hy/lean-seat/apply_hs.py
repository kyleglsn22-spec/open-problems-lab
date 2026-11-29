"""Close Claim46 Hs (end of Claim 4, deletion H3 - s0) with the paper's count h(Hs) <= 2(c - 3).
Lean's `card_nbr_sdiff_le` already gives h + 2|B| <= 2 deg; only the stated bound was too weak.
Run after apply_p0p1.py (or on a fresh mkcopy + fixes copy) from the repo root."""
p = 'Lab/HYd/Claim46.lean'
s = open(p).read()
old = "have hbound : hE (del (H3) {g i}) + 10 < 4 * deg (H3) (g i) := by"
assert s.count(old) == 1
s = s.replace(old, "have hbound : 983 * hE (del (H3) {g i}) + 11005 ≤ 3990 * deg (H3) (g i) := by")
open(p, 'w').write(s)
