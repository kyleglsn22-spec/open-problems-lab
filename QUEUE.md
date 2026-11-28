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
| 1 | Mizzi search: setup and validation on 9 vertices | [#68](../../issues/68) | Proves the tools work; about 15 minutes |
| 2 | Petersen search: setup and validation (k = 5 and 7) | [#69](../../issues/69) | Proves the tools work; about 15 minutes |
| 3 | Petersen search: k = 9, all 5-poles | [#74](../../issues/74) | Minutes |
| 4 | Mizzi search: n = 10, shard 0 of 4 | [#70](../../issues/70) | About 1.5 hours (less with pynauty) |
| 5 | Petersen search: k = 11, all 5-poles | [#75](../../issues/75) | Probably under an hour |
| 6 | Mizzi search: n = 10, shard 1 of 4 | [#71](../../issues/71) | About 1.5 hours |
| 7 | Mizzi search: n = 10, shard 2 of 4 | [#72](../../issues/72) | About 1.5 hours |
| 8 | Mizzi search: n = 10, shard 3 of 4 | [#73](../../issues/73) | About 1.5 hours |
| 9 | Petersen search: k = 13, shards 0 and 1 of 4 | [#76](../../issues/76) | A few hours, size unknown |
| 10 | Petersen search: k = 13, shards 2 and 3 of 4 | [#77](../../issues/77) | A few hours, size unknown |

When every task above is taken, there is nothing to do yet: comment on the parent issue ([#66](../../issues/66) or
[#67](../../issues/67)) and the maintainers will add the next batch (Mizzi on 11 vertices, Petersen k = 15).
