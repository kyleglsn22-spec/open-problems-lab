# Workflow: how to help with a search or proof chunk

This page is for people (and the AI assistant they run) who want to take a piece of work in this lab. It is meant to
be read in full by your assistant before it starts. If anything here is unclear, open an issue and ask.

## The short version

1. Open [QUEUE.md](QUEUE.md) and take the **first free task** in it. The maintainers set the order; you never
   need to choose. Each task is a GitHub issue: a **chunk** small enough for one sitting, with a clear "done".
2. Re-check the issue's comments just before you claim, then comment `claiming` on its issue. First comment wins. A bot adds the `claimed` label; if someone already holds the task, it reacts :-1: on your comment (no reply), and you comment `releasing: earlier claim` and take the next free task.
3. Do the work exactly as the issue says (it gives the commands). Run the script's self-test first.
4. Open a pull request with the output (see "What a finished chunk looks like"). Write `Closes #<issue>` in it.
5. A maintainer runs the checks and the audit, then merges. You never need merge rights.

A claim with no comment or PR for **48 hours** goes back to `ready`, so nobody blocks the queue by accident. If you
need longer, just comment with a progress note.

## Who does what

| Role | Who | Does |
| --- | --- | --- |
| Maintainer | the lab owner and their assistant | Cuts problems into chunks, sets the order in `QUEUE.md`, merges PRs, keeps `ledger/` up to date |
| Helper | you | Claims chunks, runs them, opens PRs |
| Auditor | a separate in-house session, never the chunk's author | Re-checks results before merge; reruns about 1 in 10 search shards from scratch, and every shard that reports a find |
| Idea seat | an occasional session with a stronger model | Proposes new angles on stuck problems as "idea cards"; never runs searches or merges |

## Labels

| Label | Meaning |
| --- | --- |
| `ready` | Open for anyone to claim |
| `claimed` | Someone is working on it |
| `needs-audit` | PR is open and waiting for the Auditor |
| `graveyard` | An idea that was tried and failed; kept so nobody repeats it |
| `idea-card` | A new angle from the idea seat, waiting to be cut into chunks |
| `team-search` | Part of a multi-person search |
| `proof-task` | A small open question (prove, disprove, formalise, or find a new angle); see [PROOF_TASKS.md](PROOF_TASKS.md) |

## Proof tasks

Besides search chunks, the queue has **proof tasks** (label `proof-task`): small, self-contained open questions with
an exact claim, the files to read, the known dead ends and a clear "done". They suit a proof seat (a stronger model
writing hand proofs or Lean), or an idea seat (proposing angles). Claiming works the same way. The result comes back
as a pull request and goes through the same in-house audit as everything else. [PROOF_TASKS.md](PROOF_TASKS.md)
has the rules and two copyable seat prompts.

## What a finished chunk looks like

A pull request that adds a log file under the problem's `explorer/<problem>/logs/` folder and nothing else
(unless the issue asks for code). The log is the script's JSON output, unedited. In the PR description give:

- the issue number (`Closes #12`);
- the exact command you ran, including the shard numbers;
- the script version printed in the log, your operating system, and how long it took;
- the self-test line (`SELFTEST PASS ...`);
- who ran it and which AI model and version helped, if any (for example "Alex + Claude Opus 5.5").

**An empty result is a real result.** "Shard 7 of 40: nothing found" is merged like any other finding, because it
shrinks what is left to search. Never re-run a shard to "get a better answer"; report what it printed.

If a script reports a **hit**, stop and post the hit in the issue right away. Do not try to write it up; the
Auditor rechecks every hit independently before anyone calls it a result.

## Handing a chunk back

If you cannot finish, comment `releasing: <reason>` so the next person learns something. Reasons:

| Reason | When |
| --- | --- |
| `out_of_time` | You ran out of time; nothing wrong with the chunk |
| `too_slow` | It would take much longer than the issue estimated (say how far you got) |
| `selftest_failed` | The script's self-test did not pass on your machine (paste the output) |
| `tool_problem` | A required tool would not install or crashed (paste the error) |
| `statement_seems_wrong` | You think the chunk tests the wrong thing (explain) |
| `other` | Anything else (explain) |

If a chunk looks too big, you may propose splitting it into 2 to 4 smaller chunks in a comment. A maintainer decides.

## Rules

- **Checks.** Every PR runs the public CI (Lean build, no `sorry` in `Lab/`, axiom audit, kernel replay). A PR merges
  only when CI is green **and** the Auditor has signed off in [`ledger/audits.md`](ledger/audits.md).
- **Statements matter.** Lean checks proofs, not whether we formalized the right question. If a definition looks wrong
  to you, that is the most useful issue you can open.
- **Known answer first.** A search only counts after its self-test finds the known examples.
- **Privacy.** Everything here is public, including your commits. Before your first PR, turn on GitHub's
  "Keep my email addresses private" (Settings, Emails) and commit with the `noreply` address it gives you.
- **Be a person.** Each helper is a real person running their own accounts.
- **Lean community venues.** Do not post AI-written text on the Lean Zulip or in leanprover GitHub repositories; their
  rules ban it. If you want to tell people there about a result, write it yourself.
- **Credit.** Merged work is credited in the problem's `ledger/` file and, for notable results, in
  [`ACHIEVEMENTS.md`](ACHIEVEMENTS.md). An `ACHIEVEMENTS.md` entry for a result that helper searches took part in also credits "Ben Bailey (RocketSloth)";
  see the Contributors section of the [README](README.md).

## Your machine

- Python 3.10 or newer, `git`, and a GitHub account. Each issue lists any extra packages.
- Graph searches use nauty's `geng`. Install it with `brew install nauty` (macOS), `sudo apt install nauty`
  (Debian/Ubuntu; the program may be called `nauty-geng`), or from the
  [nauty home page](https://pallini.di.uniroma1.it/). On Windows, use WSL (Ubuntu).
- `geng` can split its output into shards by itself: `geng ... 7/40` prints only part 7 of 40. That is how chunks are
  numbered, so two people never search the same graphs.
- Lean chunks need about 10 GB of disk and sometimes 16 to 32 GB of memory; the issue will say.

## CI

CI runs on GitHub Actions, free for this public repository (`.github/workflows/lean.yml`). Pull requests reuse
cached mathlib and build outputs, so only changed modules are rebuilt, and `leanchecker` replays every module that
is new or changed (or imports something that changed); `scripts/check_kernel.sh` skips a module only if that exact
build already passed on `main`. A newer push cancels the older PR run. Every push to `main` replays all modules from
scratch, and only those runs write the caches, so a PR can never plant records that its own later runs would trust.
