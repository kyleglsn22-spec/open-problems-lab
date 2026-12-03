# Brief: propose next proof steps for "no box-free 20-cube" (cap 19)

You are an idea generator for a small open-math lab. Your job is to PROPOSE proof ideas, not to
finish the proof. Work alone: do not spawn subagents, do not message anyone, do not touch git,
do not write anywhere except your own output folder (path given in your prompt). Do not read
anything under the `tour2/` scratch folder other than this brief: other people are working the
same brief blind and you must not see their work. Also do not read
`explorer/erdos757/aprime/tournament/` in the repo (an earlier, unrelated run of this exercise).

## The problem

A 2-colouring of the n × n × n grid is box-free if no axis-parallel box (the 8 corner cells
x∈{x1,x2}, y∈{y1,y2}, z∈{z1,z2} with x1≠x2, y1≠y2, z1≠z2) is monochromatic.
Alm–Miller (arXiv 2611.19635) proved every 21-cube has a box; the lab built box-free 16-cubes.
So the largest box-free cube has side 16..20. Target here: **no box-free 20-cube**.

Repo (read-only for you): `/home/user/open-problems-lab`, folder `explorer/box-free/`.
Read first:

- `upper/README.md`: the slot-matrix picture (box-free ⇔ every "slot matrix" S(i,j,colour) is
  C4-free), the count that gives 21, the triple reduction: cap 19 follows from S₃(20) ≤ 568 for
  every 20 × 20 × 3 stack; the structure of near-extremal triples; solver limits; the negative
  one-day probe of 2026-12-02.
- `stability/README.md`: theorem BF-9 (every C4-free 20 × 20 0/1 matrix with ≥ 95 ones embeds in
  PG(2,4): 96 = plane minus a flag; 95 = plane minus an anti-flag, or minus a flag and one more
  incidence), and the negative SAT note for Case II with one slot pinned, with the parity fact
  (each row's total slot deficiency over the six slots is even; likewise columns).
- scripts there (`pg.py`, `case2.py`, `tri*.py`, `sunflower.py`) and `README.md` one level up.
- `/mnt/project-files/box-free/neighbour-scout-dec3.md` (related problems already scouted).
  `/mnt/project-files` is a network mount: trailing slash on directory paths, never search the
  whole mount.

## The walls (pick any)

1. **Case II ("all-95")**: three slices of a 20-cube whose six slot matrices all have exactly 95
   ones. By BF-9 each slot is a known PG(2,4) piece. Show no such stack exists (or exists but
   cannot extend to a cube), by a hand argument or a computation that actually finishes. Plain
   SAT with one slot pinned did not finish even for the q = 3 analogue (12 × 12, slots at 44).
2. **Case I**: some slot has 96 ones (PG(2,4) minus a flag); the other five have 90–96.
   Not closed by BF-9, because pieces with 90–94 ones are not classified.
3. **Any other route to cap 19** (or to S₃(20) ≤ 568), including ones using more than three
   slices or all three axes at once.

Known dead ends (do not re-propose without a new ingredient): plain SAT / cube-and-conquer on
the whole case; 3-slice counting alone at 18; thin slabs (looser, not tighter); "the structure is
doubled" (false at 16); k-slice stack counting toward 17. More in `upper/README.md`.

## What to deliver

Write ONE markdown file `proposals.md` with **at most 5 proposals**, best first. Quality over
count. For each proposal use exactly these headings:

- **Title**
- **Wall** (1, 2, 3)
- **Statement** (a precise lemma/conjecture or a precise reduction; say what is assumed)
- **What it would close** (which case, and what would still remain)
- **Why it might be true / work**
- **Cheapest test** (a concrete check that could refute it, or a calibration at q = 2 or q = 3,
  in under ~1 CPU-hour)
- **Prior-art check** (what in the notes comes closest and how this differs; say honestly if it
  is a variant)
- **Evidence gathered** (what you actually ran or hand-checked now; "none" is fine)
- **Risk** (your honest chance it survives its cheapest test, and what kills it)

You MAY run small foreground computations (python3, C, under ~10 minutes each, no pip installs,
no background jobs). `pysat` and `networkx` are NOT installed, so the repo's SAT scripts will not
run as they are; write small self-contained checkers if you need them. A proposal you tested and
that survived is worth more than an untested one. Ideas you tested and killed go in a final
section "Killed during this pass" (one line each, with the witness).

Lessons from an earlier run of this exercise: seats were over-confident; conjectures that passed
random or small samples died under an adversarial search or under the very census the author
named as the cheapest test but did not run. So: run your own cheapest test if you can, test
adversarially rather than on random samples, and calibrate any q = 4 claim on q = 3 (and note
that q = 2 is degenerate).

End your file with `Time spent (your estimate, minutes): N` and `Files read: ...`. Your final
reply to me: the path of your file and a three-line summary.
