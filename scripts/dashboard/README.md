# Problems dashboard data

`build_data.py` builds the data behind the lab's problems-and-work dashboard (a claude.ai artifact).
It reads the `ledger/` front matter and Claims tables, the README results table and the git history,
plus open pull requests and issues from the GitHub API, and writes four JSON files:

| File | Rows |
| --- | --- |
| `problems.json` | one per problem ledger, with a status group (Settled, Partly settled, Working, Paused, Open, In review) and whether it is on the README results table |
| `claims.json` | one per claim in a ledger's Claims table, with how it was checked |
| `work.json` | open pull requests and issues, matched to a problem where possible |
| `activity.json` | merged pull requests on main |

```sh
git checkout main && git pull
python3 scripts/dashboard/build_data.py            # writes build/dashboard/*.json (build/ is gitignored)
python3 scripts/dashboard/build_data.py --offline  # skip GitHub; work.json is empty
```

`GITHUB_TOKEN` is used if set (the repository is public, so it is optional). Then upload the four
files to the dashboard, or ask Claude to "refresh the problems dashboard".

The status group comes from each ledger's `status:` line. Where that line does not say plainly where
the problem stands, `STATUS_OVERRIDES` in the script sets it; the ledger's own text is shown as well.
