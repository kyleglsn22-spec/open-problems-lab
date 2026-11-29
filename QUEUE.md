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
| 1 | Petersen search: k = 15, shards 1 to 23 of 24 | [#117](../../issues/117) to [#139](../../issues/139) | One issue per shard (shard K is issue #116 + K). Take the lowest free shard. Sizes vary a lot (15 minutes to about 7.5 hours on one core); each issue gives its own estimate. You may claim several at once, one per core, with a `claiming` comment on each issue |
| 2 | Erdős #757 two-gadget chains (12, 12): the remaining orbits | [#144](../../issues/144) | One task, about 3 CPU-hours (under 1 hour on 4 cores); replaces #84 shards 3 to 7 |
| 3 | Mizzi search: n = 11, shard 8 of 32 | [#104](../../issues/104) | About 2.5 hours with pynauty; setup in #92 |
| 4 | Mizzi search: n = 11, shard 9 of 32 | [#105](../../issues/105) | About 2.5 hours with pynauty; setup in #92 |
| 5 | Mizzi search: n = 11, shard 10 of 32 | [#106](../../issues/106) | About 2.5 hours with pynauty; setup in #92 |
| 6 | Mizzi search: n = 11, shard 11 of 32 | [#107](../../issues/107) | About 2.5 hours with pynauty; setup in #92 |
| 7 | Mizzi search: n = 11, shard 12 of 32 | [#108](../../issues/108) | About 2.5 hours with pynauty; setup in #92 |
| 8 | Mizzi search: n = 11, shard 13 of 32 | [#109](../../issues/109) | About 2.5 hours with pynauty; setup in #92 |
| 9 | Mizzi search: n = 11, shard 14 of 32 | [#110](../../issues/110) | About 2.5 hours with pynauty; setup in #92 |
| 10 | Mizzi search: n = 11, shard 15 of 32 | [#111](../../issues/111) | About 2.5 hours with pynauty; setup in #92 |

Done so far, no hits: Mizzi on 9 and 10 vertices, and n = 11 shards 0 to 3; Petersen k = 5 to 13; Erdős #757 chunk #83. In progress: Petersen k = 15 shard 0 (#91), Mizzi n = 11 shards 4 to 7 (#96 to #99), Erdős #757 chunks #85 and #86 (every size from 18 to 30 is claimed), and #84 shard 2. #84 shards 3 to 7 are replaced by #144.

When every task above is taken, there is nothing to do yet: comment on the parent issue ([#66](../../issues/66), [#67](../../issues/67) or [#82](../../issues/82)) and the maintainers will add the next batch (more Mizzi n = 11 shards, more Erdős #757 ideas).
