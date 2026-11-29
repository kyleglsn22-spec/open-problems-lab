# Task queue

**Helpers: take the first task in this list that is still free.** The maintainers decide the order and keep this list
up to date; you never need to choose. See [WORKFLOW.md](WORKFLOW.md) for how to do a task.

A task is **free** if its issue is open, it has no `claiming` comment from the last 48 hours, and no open pull request
mentions it. Check the issue's comments yourself (the `claimed` label can lag behind). Then comment `claiming` and
start. If two people claim within a minute, the earlier comment wins and the other takes the next free task.

**First time on a problem?** Before your first task on a problem, run that problem's self-test on your machine (the
command is in the task). If the problem's setup task below is already done by someone else, you still run the
self-test, but you do not need to claim the setup task.

Ranked by likely payoff (last re-ranked 2026-11-29). Rows 1 to 8 have free tasks; the rows under "In progress" are
fully claimed right now and are listed so nobody duplicates them.

| Order | Task | Issue | Notes |
| --- | --- | --- | --- |
| 1 | Lotka–Volterra limit cycles (LV3): 3-species food webs, 18 chunks (one sign pattern, 4 seeds each) | [#359](../../issues/359) to [#362](../../issues/362), [#337](../../issues/337) to [#350](../../issues/350) (parent [#336](../../issues/336)) | Take in this order: #359, #360, #361 (tri03, hunting order 8), #362 (tri10), then #337, #338 (tri03), #339 (tri10), #346 (omnivory), #347, #348, then the rest. `bash explorer/lv3-limit-cycles/run_chunk.sh <pattern> <seed> 4` (4 cores, about 45 to 80 minutes, resumable); self-test `python3 explorer/lv3-limit-cycles/search.py selftest`. The code is on main. A hit is a higher certified weak-focus order: tri03 order 8 or more, tri10 order 6 or more (each issue says its threshold) |
| 2 | Lotka–Volterra modules (LV3), the other 3-species sign patterns, 12 chunks | [#388](../../issues/388) to [#399](../../issues/399) (parent [#336](../../issues/336)) | Take in this order: #388, #389 (tri08, one predator and two competing prey), #390 (tri05, best so far 6), #391 (tri06, two predators and one prey, best 4), #392 (tri14, omnivory, best 3), #393 (tri15, predation loop, best 3), then #394 to #399 (tri02, tri04, tri07, tri11, tri12, tri13). Same command as the row above: `bash explorer/lv3-limit-cycles/run_chunk.sh <pattern> <seed> 4` (4 cores, about 45 to 80 minutes, resumable). Goal: push every 3-species module as far as it goes; post any order above the issue's 'best so far' right away |
| 3 | Erdős #757 two-gadget chains (11, 13): chunks 0 to 53 of 54 | [#170](../../issues/170) to [#227](../../issues/227) (parent [#82](../../issues/82)) | Chunk number is in each title (0 to 25 are #170 to #195; then #197, #198, #200, #201, #203, #204, #205, #206, #208 to #227). 4 cores, about 45 minutes (up to 1.5 hours), resumable with `--log`. Full instructions in #170 |
| 4 | C37 degree 5: look for a sensitivity-14 function with one-permutation symmetry, chunks 0 to 15 of 16 | [#232](../../issues/232) to [#247](../../issues/247) (parent [#230](../../issues/230)) | Chunk number is in each title (K = 0 to 12 are #232 to #244; 13 is #247, 14 is #245, 15 is #246). One process using 4 cores, at most about 45 minutes (chunk 0: 90), resumable. Only the 17 prime-order symmetry types are run. A find would be a new record for C37 |
| 5 | Erdős #1186: multistart over general circle colourings, chunks 0 to 9 of 10 | [#248](../../issues/248) to [#258](../../issues/258) (parent [#231](../../issues/231)) | Chunk number is in each title (0 to 2 are #248 to #250; 3 to 9 are #252 to #258). 4 cores, about 30 to 60 minutes, resumable. Low odds, but a hit would be a record |
| 6 | Path partition: smaller K_n / K_{n,n} counterexamples (`kn-split`, `bip-below`, `k8`), 12 chunks | [#265](../../issues/265) to [#275](../../issues/275), [#277](../../issues/277) (parent [#264](../../issues/264)) | #265 to #268 `kn-split` (1 to 4 split classes); #269, #270 `bip-below` (4 and 5 left classes); #271 to #275 and #277 `k8` shards 0, 2, 3, 4, 5, 1. One core, about 45 to 60 minutes each, resumable. Python + numpy + scipy; self-test `python3 explorer/path-partition/hunt.py selftest`. A hit beats a Lean-checked record (64 or 48) |
| 7 | Fasi–Higham diagonal case (k = m): exact coefficient scans, 4 `diag` + 3 `mink` chunks | [#321](../../issues/321) to [#327](../../issues/327) (parent [#320](../../issues/320)) | #321 to #324 `diag` (odd m = 51 to 113); #325 to #327 `mink` (odd m = 33 to 51). Python 3 only, one core, 45 to 80 minutes, resumable per m. Self-test `python3 explorer/fasi-higham/scan.py --selftest`. A negative diagonal coefficient would disprove the open case |
| 8 | Erdős #64: cubic graphs on 54 vertices with no 4-, 8- or 16-cycle, 17 chunks | [#368](../../issues/368) to [#384](../../issues/384) (parent [#367](../../issues/367)) | Chunk name (c00 to c16) is in each title. One core, about 10 to 60 minutes each (up to 2× on a slower machine), resumable. Python 3 + a C compiler; self-test `python3 explorer/erdos64/hunt64.py selftest`. A hit would answer a $1000 Erdős problem; expected result is empty, which raises the cubic bound to 56 |

**In progress (all claimed):** Mizzi n = 11 shards 24 to 31 ([#289](../../issues/289) to [#296](../../issues/296)), Petersen k = 15 shards ([#117](../../issues/117) to [#139](../../issues/139), the open ones),
Mizzi n = 11 shards 22 and 23 ([#156](../../issues/156), [#157](../../issues/157)), Erdős #757 [#86](../../issues/86)
(sizes 18 to 30) and [#84](../../issues/84) shard 2. If a claim there goes 48 hours without an update, it becomes free
again and moves back into the table.

Done so far, no hits: Mizzi on 9 and 10 vertices, and n = 11 shards 0 to 21; Alon d = 2 for n = 9 to 22 (#199, #202); Petersen k = 5 to 13 and several k = 15
shards; Erdős #757 chunk #83 and the whole (12, 12) chain class (#144: all 1,050 orbits UNSAT).

When every task above is taken, there is nothing to do yet: comment on the parent issue ([#66](../../issues/66), [#67](../../issues/67), [#82](../../issues/82), [#230](../../issues/230), [#231](../../issues/231), [#264](../../issues/264), [#336](../../issues/336) or [#367](../../issues/367)) and the maintainers will add the next batch.
