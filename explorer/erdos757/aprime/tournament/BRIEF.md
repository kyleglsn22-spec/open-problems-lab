# Brief: propose next proof steps for Erdős #757 (conjecture A′)

You are an idea generator for a small open-math lab. Your job is to PROPOSE proof ideas, not to
prove the conjecture. Work alone: do not spawn subagents, do not message anyone, do not touch git,
do not write anywhere except your own output file (path given in your prompt). Do not read
anything under the `tour/` scratch folder other than this brief: other people are working the
same brief blind and you must not see their work.

## The problem

Repo (read-only for you): `/home/user/open-problems-lab`, folder `explorer/erdos757/aprime/`.
The target is conjecture A′ / the sharper T*: for a Q8-free (in fact F7- and Q8-free, sparse,
linear) 3-uniform hypergraph, 9τ ≤ 3n + m, with only the 14-point "blocks" exactly tight.
"Slack" s = 3n + m − 9τ. A′ implies the upper-bound constant 5/9 for Erdős #757 is exact.
Definitions, proved lemmas and the honest list of what is open are in:

- `README.md` (definitions, Lemmas 0–13, T*, "Where this leaves a full proof")
- `STRUCTURE.md` (conditional structure theorem: a smallest counterexample is an "atom" on ≥ 29 points)
- `NEGATIVE.md` (dead ends; READ THIS FIRST so you do not re-propose them)
- `ATOM3.md` §9–13, `ATOM3C.md` §6–10, `ATOM3B.md` (atom case, 3-edge cuts, EDGE3)
- `CASEA.md` §3 (tight family (A), conjecture LOC, the open "window")
- `STARS.md`, `GAD.md`, `DOORS.md`, `JOBA.md`, `EDGE3.md`, `CONJB.md` as needed
- working notes with more dead ends: `/mnt/project-files/notes/erdos757-hardcore/` (e.g.
  `case-a-new-ideas.md`, `residue-222.md`, `loc-swap-route.md`). `/mnt/project-files` is a network
  mount: use a trailing slash on directory paths and never search the whole mount.

Terminology trap: in the repo "forced" means "in NO minimum transversal".

## The three walls (pick any; you need not cover all)

1. **HT5″** (`ATOM3.md` §10–13): on ≥ 25 points every HT5 configuration lies in a tight set.
   Holds on all data ≤ 21 points. Partial tools: Lemma T3, MERGE3, Lemma LC, the 19-point shape.
   Missing step in the 19-point shape: getting the point b into the tight set.
2. **Shape (α)/ROT and shape (β)** of the (2,2,2) residue (`ATOM3C.md` §6–10): the
   "rotating triangle" conjecture ROT; shape is Fano minus the line x1x2x3 with split centre.
   Tools: Lemmas C5–C11 (MERGE-X, MERGE-V), C7 (slack-2 Lemma 11).
3. **Case (A)** (`CASEA.md` §3.5–3.6): near-cubic circuits on 9k+2 points need τ ≤ 4k; counting
   plus local swaps leave the window (6k+2)/4 ≤ h ≤ 2.5k hubs open. Parked for lack of a global
   idea. The lab's own diagnosis: a proof needs a GLOBAL idea that explains why 14 is special
   and really uses F7/Q8-freeness.

## What to deliver

Write ONE markdown file with **at most 5 proposals**, best first. Quality over count; 2 strong
proposals beat 5 weak ones. For each proposal use exactly these headings:

- **Title**
- **Wall** (1, 2, 3, or "global")
- **Statement** (a precise lemma/conjecture or a precise reduction; say what is assumed)
- **What it would close** (which open item, and what would still remain)
- **Why it might be true / work** (the actual mathematical reason, in a few lines)
- **Cheapest test** (a concrete check on existing scripts/data that could refute it in under
  ~1 CPU-hour; name the script or data file if you can)
- **Prior-art check** (which sections of NEGATIVE.md / the notes come closest, and how this differs.
  If it is a variant of something tried, say so honestly)
- **Evidence gathered** (anything you actually ran or hand-checked now; "none" is fine)
- **Risk** (your own honest guess at the chance it survives its cheapest test, and what kills it)

You MAY run small foreground computations (python3, existing repo scripts, under ~10 minutes
each, no pip installs, no background jobs) to sanity-check an idea before you propose it. A
proposal that you tested and that survived is worth more than an untested one; a proposal you
tested and killed should be listed in a short final section "Killed during this pass" (one line
each) rather than proposed.

Lessons the lab has already paid for: test any inequality with |X| ≥ 3 and on the full
small-class enumerations, not only near-tight files, before proposing it; grep NEGATIVE.md
before proposing any weight scheme or local reduction.

End your file with a line `Time spent (your estimate, minutes): N` and
`Files read: ...` (short list). Your final reply to me should be just the path of your file and
a three-line summary.
