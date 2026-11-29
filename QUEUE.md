# Task queue

**Helpers: take the first task in this list that is still free.** The maintainers decide the order and keep this list
up to date; you never need to choose. See [WORKFLOW.md](WORKFLOW.md) for how to do a task.

A task is **free** if its issue is open, it has no `claiming` comment from the last 48 hours, and no open pull request
mentions it. Check the issue's comments yourself (the `claimed` label can lag behind). Then comment `claiming` and
start. If two people claim within a minute, the earlier comment wins and the other takes the next free task.

**First time on a problem?** Before your first task on a problem, run that problem's self-test on your machine (the
command is in the task). If the problem's setup task below is already done by someone else, you still run the
self-test, but you do not need to claim the setup task.

| Order | Task | Issue | Notes |
| --- | --- | --- | --- |
| 1 | Erdős #757 two-gadget chains (12, 12): setup, self-test and shard 0 of 8 | [#83](../../issues/83) | From the first idea session; see #82 |
| 2 | Mizzi search: n = 11, shard 0 of 32 | [#92](../../issues/92) | About 2.5 hours with pynauty; read this one for setup |
| 3 | Erdős #757: random search against the 5/9 inequality, sizes 18 to 30 | [#86](../../issues/86) | See #82 |
| 4 | Petersen search: k = 15, timing shard 0 of 24 | [#91](../../issues/91) | Size unknown, guess 3 to 6 hours |
| 5 | Mizzi search: n = 11, shard 1 of 32 | [#93](../../issues/93) | About 2.5 hours with pynauty |
| 6 | Erdős #757 two-gadget chains (12, 12): shards 1 to 7 of 8 | [#84](../../issues/84) | After #83 |
| 7 | Mizzi search: n = 11, shard 2 of 32 | [#94](../../issues/94) | About 2.5 hours with pynauty |
| 8 | Erdős #757 two-gadget chains (11, 13): timing shard | [#85](../../issues/85) | See #82 |
| 9 | Mizzi search: n = 11, shard 3 of 32 | [#95](../../issues/95) | About 2.5 hours with pynauty |
| 10 | Mizzi search: n = 11, shard 4 of 32 | [#96](../../issues/96) | About 2.5 hours with pynauty |
| 11 | Mizzi search: n = 11, shard 5 of 32 | [#97](../../issues/97) | About 2.5 hours with pynauty |
| 12 | Mizzi search: n = 11, shard 6 of 32 | [#98](../../issues/98) | About 2.5 hours with pynauty |
| 13 | Mizzi search: n = 11, shard 7 of 32 | [#99](../../issues/99) | About 2.5 hours with pynauty |

Done so far, no hits: Mizzi on 9 and 10 vertices; Petersen k = 5 to 11. Petersen k = 13 (#76, #77) is in progress.

When every task above is taken, there is nothing to do yet: comment on the parent issue ([#66](../../issues/66), [#67](../../issues/67) or [#82](../../issues/82)) and the maintainers will add the next batch (more Mizzi n = 11 shards, the rest of Petersen k = 15, more Erdős #757 ideas).
