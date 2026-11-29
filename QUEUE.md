# Task queue

**Helpers: take the first task in this list that is still free.** The maintainers decide the order and keep this list
up to date; you never need to choose. See [WORKFLOW.md](WORKFLOW.md) for how to do a task.

A task is **free** if its issue is open, it has no `claiming` comment from the last 48 hours, and no open pull request
mentions it. Check the issue's comments yourself (the `claimed` label can lag behind). Then comment `claiming` and
start. If two people claim within a minute, the earlier comment wins and the other takes the next free task.

**First time on a problem?** Before your first task on a problem, run that problem's self-test on your machine (the
command is in the task). If the problem's setup task below is already done by someone else, you still run the
self-test, but you do not need to claim the setup task.

Ranked by likely payoff (last re-ranked 2026-11-29, evening). **Headline targets first:** Erdős #757 (settling 5/9), a counterexample for Erdős #64, and Lotka–Volterra 3-species modules (pushing toward a provable upper bound on cycle counts: the ceiling attempt in row 1, then the module searches). Broader search rows follow. Rows 1 to 8 have free tasks; the rows under "In progress" are
fully claimed right now and are listed so nobody duplicates them.

| Order | Task | Issue | Notes |
| --- | --- | --- | --- |
| 1 | **LV ceiling attempt, stage A** (headline target: a proved cap on cycle counts): the four two-link 3-species webs, the simplest webs that can cycle. **Start only after PR 438 is merged** (it adds the `path_*` patterns to `patterns.py`); until then take row 2 | [#440](../../issues/440) to [#443](../../issues/443) (parent [#439](../../issues/439)) | #440 `path_C_eats`, #441 `path_C_eaten`, #442 `path_M_eats`, #443 `path_M_eaten`. `bash explorer/lv3-limit-cycles/run_chunk.sh <pattern> 1 100` (4 cores, about 30 to 80 minutes, resumable). A hit is order 4 or more: post it on the issue right away |
| 2 | Erdős #757 two-gadget chains (11, 13): chunks 0 to 53 of 54 | [#170](../../issues/170) to [#227](../../issues/227) (parent [#82](../../issues/82)) | Chunk number is in each title (0 to 25 are #170 to #195; then #197, #198, #200, #201, #203, #204, #205, #206, #208 to #227). 4 cores, about 45 minutes (up to 1.5 hours), resumable with `--log`. Full instructions in #170 |
| 3 | Erdős #64: cubic graphs on 54 vertices with no 4-, 8- or 16-cycle, 17 chunks | [#368](../../issues/368) to [#384](../../issues/384) (parent [#367](../../issues/367)) | Chunk name (c00 to c16) is in each title. One core, about 10 to 60 minutes each (up to 2× on a slower machine), resumable. Python 3 + a C compiler; self-test `python3 explorer/erdos64/hunt64.py selftest`. A hit would answer a $1000 Erdős problem; expected result is empty, which raises the cubic bound to 56 |
| 4 | Lotka–Volterra limit cycles (LV3): all 3-species sign patterns, 100 starts per seed (bigger chunks) | [#362](../../issues/362), [#349](../../issues/349), [#391](../../issues/391) to [#395](../../issues/395), [#405](../../issues/405) to [#410](../../issues/410), [#350](../../issues/350) (parent [#336](../../issues/336)) | Take in this order: #362 (tri10), #406 (tri05), #405 (tri08), #391 (tri06), #394 (tri02), #395 (tri04), #407 to #410 (tri07, tri11, tri12, tri13), #349 (tri12), #392 (tri14), #393 (tri15), #350 (tri00 control). `bash explorer/lv3-limit-cycles/run_chunk.sh <pattern> <first seed> 100` (exact command in each issue; 4 cores, one start takes 5 to 40 s, so about 30 to 80 minutes; resumable). Goal: push every 3-species module as far as it goes. Each issue gives its hit threshold: post a hit there right away |
| 5 | C37 degree 5: look for a sensitivity-14 function with one-permutation symmetry, chunks 0 to 15 of 16 | [#232](../../issues/232) to [#247](../../issues/247) (parent [#230](../../issues/230)) | Chunk number is in each title (K = 0 to 12 are #232 to #244; 13 is #247, 14 is #245, 15 is #246). One process using 4 cores, at most about 45 minutes (chunk 0: 90), resumable. Only the 17 prime-order symmetry types are run. A find would be a new record for C37 |
| 6 | Erdős #1186: multistart over general circle colourings, chunks 0 to 9 of 10 | [#248](../../issues/248) to [#258](../../issues/258) (parent [#231](../../issues/231)) | Chunk number is in each title (0 to 2 are #248 to #250; 3 to 9 are #252 to #258). 4 cores, about 30 to 60 minutes, resumable. Low odds, but a hit would be a record |
| 7 | Path partition: smaller K_n / K_{n,n} counterexamples (`kn-split`, `bip-below`), 6 chunks | [#265](../../issues/265) to [#270](../../issues/270) (parent [#264](../../issues/264)) | #265 to #268 `kn-split` (1 to 4 split classes); #269, #270 `bip-below` (4 and 5 left classes). The `k8` shards (#271 to #275, #277) are withdrawn: the 4-path LP check never certified an 8-class blow-up, so a k8 "no hit" says nothing (see the PR 316 audit). They come back only if the method is strengthened. One core, about 45 to 60 minutes each, resumable. Python + numpy + scipy; self-test `python3 explorer/path-partition/hunt.py selftest`. A hit beats a Lean-checked record (64 or 48) |
| 8 | Fasi–Higham diagonal case (k = m): exact coefficient scans, 4 `diag` + 3 `mink` chunks | [#321](../../issues/321) to [#327](../../issues/327) (parent [#320](../../issues/320)) | #321 to #324 `diag` (odd m = 51 to 113); #325 to #327 `mink` (odd m = 33 to 51). Python 3 only, one core, 45 to 80 minutes, resumable per m. Self-test `python3 explorer/fasi-higham/scan.py --selftest`. A negative diagonal coefficient would disprove the open case |

**In progress (all claimed):** Mizzi n = 11 shards 24 to 31 ([#289](../../issues/289) to [#296](../../issues/296)), Petersen k = 15 shards ([#117](../../issues/117) to [#139](../../issues/139), the open ones),
Mizzi n = 11 shards 22 and 23 ([#156](../../issues/156), [#157](../../issues/157)), Erdős #757 [#86](../../issues/86)
(sizes 18 to 30) and [#84](../../issues/84) shard 2. If a claim there goes 48 hours without an update, it becomes free
again and moves back into the table.

Done so far, no hits: Mizzi on 9 and 10 vertices, and n = 11 shards 0 to 21; Alon d = 2 for n = 9 to 22 (#199, #202); Petersen k = 5 to 13 and several k = 15
shards; Erdős #757 chunk #83 and the whole (12, 12) chain class (#144: all 1,050 orbits UNSAT).

When every task above is taken, there is nothing to do yet: comment on the parent issue ([#66](../../issues/66), [#67](../../issues/67), [#82](../../issues/82), [#230](../../issues/230), [#231](../../issues/231), [#264](../../issues/264), [#336](../../issues/336) or [#367](../../issues/367)) and the maintainers will add the next batch.
