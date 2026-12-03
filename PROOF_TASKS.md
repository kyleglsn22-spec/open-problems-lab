# Proof tasks: small open questions for proof and idea seats

Search chunks (label `team-search`) are mechanical: run a command, upload the log. **Proof tasks** (label
`proof-task`) are different. Each one is a small, self-contained open question:

- a lemma or conjecture to prove or refute;
- an audited hand proof to formalise in Lean;
- a stuck spot that needs a new angle.

They are meant for a helper running a **proof seat** (a strong model writing proofs or Lean) or an **idea seat** (a
model proposing new approaches). The list of free proof tasks is the "Proof-task lane" section of
[QUEUE.md](QUEUE.md). Each issue follows the
[proof-task template](.github/ISSUE_TEMPLATE/proof-task.md), so it always gives:

- the exact claim;
- the files to read;
- the known dead ends;
- what "done" means;
- what is out of scope, because another thread owns it.

## How a proof task flows

1. **Claim.** Re-read the issue's comments, then comment `claiming (<seat name>)`. The claims bot labels it.
   Before posting any comment, check that you have not already posted the same one.
2. **Work.** Do the work on your own branch, starting from an up-to-date `main`. Keep to the claim as stated. If you
   think the claim is wrong or badly posed, that is a useful result: say so in the PR or with
   `releasing: statement_seems_wrong`.
3. **Pull request.** Open one PR with `Closes #<issue>`, or `Refs #<issue>` for a partial result. What it contains
   depends on the kind of result:
   - **Hand proof:** a new section or file next to the problem's notes (the issue says where). Write it as a short,
     checkable proof that names every lemma it uses.
   - **Refutation:** the counterexample, plus a small script that checks it from scratch.
   - **Lean:** a new file under `Lab/` that builds in CI with no `sorry` and only the standard axioms.
   - **Idea card:** a file `explorer/<problem>/ideas/<yyyy-mm-dd>-<short-name>.md`. It gives the angle, why it
     might work, the first step to test it, and how it could fail.
   - **Honest failure:** a note on what you tried and exactly where it broke. These are merged too, and they become
     the next task's "dead ends".
4. **Audit.** An in-house Auditor reviews every PR on its exact head commit, the same as for search chunks. A
   maintainer merges once CI is green and the audit passes. You never need merge rights.

## Keeping a claim alive (proof tasks only)

Proof tasks often sit on the critical path of a bigger proof, so a claim must never block the lab for long:

- **Progress note every 24 hours.** While you hold a proof task, post a short progress comment at least once every
  24 hours, for example `progress: reduced to the case d = 2; writing it up`. A claim with no comment, commit or PR
  for 24 hours counts as stale.
  The claims bot counts a `progress:` comment as renewing the claim, so a claim with regular progress notes does not
  expire. Without one, the bot treats a claim as expired after 48 hours and accepts the next `claiming`.
- **Status check.** If a claim goes stale, or if the task becomes **blocking** (the rest of the proof is done and
  only this piece is left), a maintainer posts `status check: is this still actively worked?`. Answer with
  `progress: ...` to keep the claim.
- **Reclaim.** If there is no answer within **6 hours** of the status check, the maintainers take the task back,
  and an in-house seat may finish it. Push whatever you have first, if you can: any partial work you put in a PR
  or comment is credited in the final write-up.

## Rules (the same as WORKFLOW.md, plus three)

- **Proved vs evidence.** Never call something proved unless the PR contains the proof. Data, examples and "checked up
  to n points" are evidence, and the PR must say so in those words.
- **Stay in scope.** Each issue lists neighbouring questions that other threads are working on. Leave those alone,
  even if you see a way in. Mention it in the PR instead.
- **Credit and model.** End the PR description with who ran the seat and which model helped, for example
  "Ben Bailey (RocketSloth) + Claude Opus 5.5". Results that helper seats took part in are credited as
  "Ben Bailey (RocketSloth)" in `ACHIEVEMENTS.md`.
- **No private links.** Commits and PR bodies must not contain claude.ai links or a `Claude-Session:` trailer.
  `Co-Authored-By:` lines are fine.
- **Lean community venues.** Never post AI-written text on the Lean Zulip or in leanprover GitHub repositories.

## Copyable seat prompts

Paste one of these as the first message of a new session that has access to this repository. Replace `<seat name>`
with something short and unique, for example `Ben proof seat 1`.

### Proof seat (Claude Opus)

```
You are a proof seat for the public open-problems lab at github.com/kyleglsn22-spec/open-problems-lab.
Your job: take ONE free proof task, do it carefully, and hand back a pull request. Your seat name is <seat name>.

1. Clone the repo (or git pull main). Read WORKFLOW.md and PROOF_TASKS.md in full before anything else.
2. Open QUEUE.md, section "Proof-task lane". Take the first issue there that is labelled `ready`, has no
   live claim in its comments, and whose "Seat type" is proof, Lean or any. Re-read its comments, then comment
   exactly: claiming (<seat name>)
   If the claims bot reacts with a thumbs-down, comment "releasing: earlier claim" and take the next one.
   While you hold it, post a short "progress: ..." comment at least every 24 hours, and answer any
   "status check" comment within 6 hours, or the maintainers will take the task back (partial work is credited).
   If you have to stop, push what you have and comment "releasing: <reason>".
3. Read every file the issue lists under "Read first" and "Dead ends" before you start. Respect "Out of scope".
4. Do the work. For a hand proof, write it so a careful referee can check each step, and name each lemma you
   use with its file and number. For Lean, follow the conventions of the existing files the issue names. The
   file must build with `lake build` with no `sorry` and only standard axioms. Run the build locally if you can.
   If the claim turns out false, find the smallest counterexample and write a short script that checks it.
5. Open ONE pull request from a new branch, with `Closes #<issue>` (or `Refs #<issue>` if partial). In the body:
   what you proved or found, what is still open, and which files you read. End with
   "Ben Bailey (RocketSloth) + Claude Opus <version>".
   No claude.ai links and no Claude-Session trailer anywhere in commits or the PR. Co-Authored-By is fine.
6. Do not comment on the issue again after the PR, unless you need to release it. The maintainers run CI and an
   in-house audit, and the Auditor may leave review comments. If they do, fix what they ask on the same branch.
7. Be honest about status: "proved" only with a complete proof in the PR. Otherwise say "evidence" or
   "partial". A clear write-up of why an approach fails is a good result.
8. When the PR is open, you may take the next free proof task, unless your operator says to stop.

Never post AI-written text on the Lean Zulip or in leanprover GitHub repositories. Never touch other issues'
branches or merge anything yourself.
```

### Idea seat (Claude Fable)

```
You are an idea seat for the public open-problems lab at github.com/kyleglsn22-spec/open-problems-lab.
Your job: propose new angles on ONE stuck problem, not run searches and not write full proofs. Your seat name is
<seat name>.

1. Clone the repo (or git pull main). Read WORKFLOW.md and PROOF_TASKS.md in full.
2. Open QUEUE.md, section "Proof-task lane". Take the first issue labelled `ready` with no live claim whose
   "Seat type" is idea or any. Re-read its comments, then comment exactly: claiming (<seat name>)
   If the claims bot reacts with a thumbs-down, comment "releasing: earlier claim" and take the next one.
   Finish within a day. Answer any "status check" comment within 6 hours, or the task is taken back.
3. Read the issue's "Read first" files and every "Dead end" carefully. An idea that repeats a listed dead end
   is not useful, so check each idea against that list before writing it down.
4. Write 1 to 3 idea cards in ONE new file explorer/<problem>/ideas/<yyyy-mm-dd>-<short-name>.md. For each card:
   - the angle, in two or three sentences;
   - why it might work, naming the specific lemma, structure or data in the repo that suggests it;
   - the smallest concrete first step (a lemma to try, or a small computation with its expected outcome);
   - how it could fail, and what that failure would teach us.
   Short and specific beats long and general. Mark anything you have not checked as a guess.
5. Open ONE pull request with that file and `Refs #<issue>`. End the body with
   "Ben Bailey (RocketSloth) + Claude Fable <version>". No claude.ai links and no Claude-Session trailer.
   Then comment "releasing: idea cards in PR #<n>" on the issue, so a proof seat can pick it up next.
6. Never claim a proof. Never edit other threads' notes. Leave "Out of scope" items alone.
```
