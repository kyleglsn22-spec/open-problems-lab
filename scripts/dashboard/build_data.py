#!/usr/bin/env python3
"""Build the data files behind the lab's problems-and-work dashboard.

Reads the repository (ledger front matter and claim tables, the README results
table, git history) and the GitHub API (open pull requests and issues), and
writes four JSON files of rows:

  problems.json   one row per problem ledger (plus problems that so far exist
                  only in an open pull request)
  claims.json     one row per claim in a ledger's "## Claims" table
  work.json       open pull requests and issues, each linked to a problem
                  where one can be matched
  activity.json   merged pull requests on main, one row per PR, by day

Usage (from the repository root):

  python3 scripts/dashboard/build_data.py [--out build/dashboard] [--offline]

GITHUB_TOKEN is used if set; the repository is public, so it is optional.
--offline skips the GitHub API (work.json is then empty).
"""
from __future__ import annotations

import argparse
import base64
import json
import os
import re
import subprocess
import sys
import urllib.request
from datetime import datetime, timezone
from pathlib import Path

REPO = "kyleglsn22-spec/open-problems-lab"
WEB = f"https://github.com/{REPO}"
API = f"https://api.github.com/repos/{REPO}"

# Ledger files that are not one problem each.
NOT_PROBLEMS = {"audits", "novelty-check", "shortlist", "henning-yeo-plan", "TEMPLATE"}

# Where a ledger's free-text status does not say plainly where the problem
# stands, this says it. The ledger's own status text is always shown as well.
STATUS_OVERRIDES = {
    "erdos-757": "Open",          # bounds proved in Lean; the constant itself is open
    "davenport-vebk": "Settled",  # status says "active", but the disproof is Lean-checked (DAV-1)
}

GROUPS = ["Settled", "Partly settled", "Working", "Paused", "Open", "In review"]


# ---------------------------------------------------------------- helpers

def git(*args: str) -> str:
    return subprocess.run(["git", *args], capture_output=True, text=True, check=True).stdout


def gh_get(path: str):
    """GET from the GitHub API, following pagination."""
    url = path if path.startswith("http") else f"{API}{path}"
    headers = {"Accept": "application/vnd.github+json", "User-Agent": "open-problems-lab-dashboard"}
    tok = os.environ.get("GITHUB_TOKEN")
    if tok:
        headers["Authorization"] = f"Bearer {tok}"
    out = []
    while url:
        req = urllib.request.Request(url, headers=headers)
        with urllib.request.urlopen(req, timeout=30) as r:
            data = json.load(r)
            link = r.headers.get("Link", "")
        if isinstance(data, dict):
            return data
        out.extend(data)
        m = re.search(r'<([^>]+)>;\s*rel="next"', link)
        url = m.group(1) if m else None
    return out


def front_matter(text: str) -> dict:
    m = re.match(r"^---\n(.*?)\n---\n", text, re.S)
    if not m:
        return {}
    fm = {}
    for line in m.group(1).splitlines():
        k, _, v = line.partition(":")
        if v:
            fm[k.strip()] = v.strip()
    return fm


def heading(text: str) -> str:
    m = re.search(r"^# (.+)$", text, re.M)
    return m.group(1).strip() if m else ""


def plain(s: str) -> str:
    """Markdown cell to plain text."""
    s = re.sub(r"\[([^\]]+)\]\([^)]+\)", r"\1", s)
    s = s.replace("**", "").replace("`", "")
    return re.sub(r"\s+", " ", s).strip()


def short(s: str, n: int = 220) -> str:
    s = plain(s)
    return s if len(s) <= n else s[: n - 1].rsplit(" ", 1)[0] + "…"


def claims_table(text: str):
    """Rows of the first table under '## Claims'."""
    m = re.search(r"^## Claims\s*\n(.*?)(?=^## |\Z)", text, re.M | re.S)
    if not m:
        return []
    rows, header = [], None
    for line in m.group(1).splitlines():
        if not line.startswith("|"):
            if header and rows:
                break
            continue
        cells = [c.strip() for c in re.split(r"(?<!\\)\|", line.strip()[1:].rstrip().removesuffix("|"))]
        if header is None:
            header = [c.lower() for c in cells]
            continue
        if set(line.replace("|", "").strip()) <= set("- :"):
            continue
        if len(cells) < len(header):
            continue
        if len(cells) > len(header):  # a "|" inside the claim text (e.g. |A|)
            extra = len(cells) - len(header)
            cells = [cells[0], " | ".join(cells[1 : 2 + extra]), *cells[2 + extra :]]
        rows.append(dict(zip(header, cells)))
    return rows


def evidence_of(c: dict) -> str:
    """Text that says whether a claim is a Lean proof: claim prefix, then evidence."""
    return c.get("claim", "")[:5] + " " + c.get("evidence", "")


def claim_state(status: str, evidence: str = "") -> str:
    s = status.lower()
    if any(w in s for w in ("withdrawn", "retracted", "audit fail", "verdict: fail")):
        return "Withdrawn"
    if s.strip() in ("draft", "open", "in progress") or s.startswith("draft"):
        return "In progress"
    audited = "audit" in s and not re.search(r"audit (pending|awaiting)|(awaiting|pending) (internal )?audit", s)
    lean = any(w in s for w in ("lean", "proved", "formalized", "merged")) or (
        re.search(r"\.lean\b|Lab/|^Lean", evidence) is not None)
    computer = any(w in s for w in ("solver", "comput", "checked", "cp-sat", "verified"))
    if lean:
        return "Lean-checked + audited" if audited else "Lean-checked"
    if computer or audited:
        return "Computer-checked + audited" if audited else "Computer-checked"
    return "Other"


def group_for(slug: str, status: str) -> str:
    if slug in STATUS_OVERRIDES:
        return STATUS_OVERRIDES[slug]
    s = status.lower()
    first, _, rest = s.partition(";")
    settled = any(w in first for w in ("solved", "disproved", "refuted", "conjecture false", "formalized"))
    if settled:
        return "Partly settled" if re.search(r"\bopen\b", rest) else "Settled"
    if first.startswith("active") or "in progress" in first:
        return "Working"
    if first.startswith("paused"):
        return "Paused"
    if first.startswith("open"):
        return "Open"
    return "Open"


def kind_for(problem: str) -> str:
    p = problem.lower()
    if "erdős" in p or "erdos" in p:
        return "Erdős problem"
    if "tao constant" in p:
        return "Tao constant"
    return "Published conjecture"


def lab_folder(lean_statement: str) -> str:
    m = re.search(r"Lab/([A-Za-z0-9_]+)", lean_statement or "")
    return m.group(1) if m else ""


def readme_folders(readme: str) -> set[str]:
    """Lab folders linked from the README's Results table."""
    m = re.search(r"^## Results\s*\n(.*?)(?=^## )", readme, re.M | re.S)
    return set(re.findall(r"\(Lab/([A-Za-z0-9_]+)/", m.group(1) if m else ""))


def readme_results(readme: str) -> dict[str, str]:
    """First 'Result' cell per Lab folder in the README results table."""
    m = re.search(r"^## Results\s*\n(.*?)(?=^## )", readme, re.M | re.S)
    out = {}
    for line in (m.group(1) if m else "").splitlines():
        cells = [c.strip() for c in line.strip().strip("|").split(" | ")]
        if len(cells) < 3:
            continue
        f = re.search(r"\(Lab/([A-Za-z0-9_]+)/", cells[2])
        if f and f.group(1) not in out:
            out[f.group(1)] = plain(cells[1])
    return out


# ---------------------------------------------------------------- builders

def build_problem(slug: str, text: str, *, readme_set, readme_res, in_review_pr=None):
    fm = front_matter(text)
    status = fm.get("status", "")
    claims = claims_table(text)
    folder = lab_folder(fm.get("lean_statement", "")) or next(
        (lab_folder(c.get("evidence", "")) for c in claims if lab_folder(c.get("evidence", ""))), "")
    states = [claim_state(c.get("status", ""), evidence_of(c)) for c in claims]
    first_claim = plain(claims[0].get("claim", "")) if claims else ""
    if in_review_pr:
        group = "In review"
    else:
        group = group_for(slug, status)
    if group in ("Settled", "Partly settled") and folder and folder not in readme_set:
        readme = "Missing"
    elif folder and folder in readme_set:
        readme = "Listed"
    else:
        readme = "Not applicable"
    if in_review_pr:
        first_added = last_changed = None
    else:
        path = f"ledger/{slug}.md"
        first_added = (git("log", "--diff-filter=A", "--format=%as", "--", path).split() or [None])[-1]
        last_changed = (git("log", "-1", "--format=%as", "--", path, f"Lab/{folder}" if folder else path).split() or [None])[0]
    src = fm.get("source", "")
    src_url = (re.search(r"https?://\S+", src) or [None])[0] if src else None
    if src_url:
        src_url = src_url.rstrip(").,;")
    return {
        "id": slug,
        "name": heading(text) or slug,
        "problem": plain(fm.get("problem", "")),
        "kind": kind_for(fm.get("problem", "") + " " + heading(text)),
        "group": group,
        "status": plain(status),
        "headline": readme_res.get(folder) or short(first_claim, 180),
        "claims": len(claims),
        "lean_checked": sum(s.startswith("Lean") for s in states),
        "computer_checked": sum(s.startswith("Computer") for s in states),
        "audited": sum("audited" in s.lower() for s in states),
        "lean_folder": folder,
        "readme": readme,
        "source_url": src_url,
        "ledger_url": (in_review_pr["html_url"] + "/files") if in_review_pr else f"{WEB}/blob/main/ledger/{slug}.md",
        "first_added": first_added,
        "last_changed": last_changed,
        "review_pr": in_review_pr["number"] if in_review_pr else None,
    }, [
        {
            "problem_id": slug,
            "claim_id": plain(c.get("id", "")),
            "claim": short(c.get("claim", ""), 260),
            "status": plain(c.get("status", "")),
            "state": claim_state(c.get("status", ""), evidence_of(c)),
            "author": plain(next((v for k, v in c.items() if k.startswith("author")), "")),
        }
        for c in claims
    ]


def claim_prefixes(claims) -> dict[str, str]:
    """'AB' -> 'albertson-berman', from claim ids like 'AB-1' or '757-2'."""
    out = {}
    for c in claims:
        m = re.match(r"([A-Za-z0-9]+)-", c["claim_id"])
        if m:
            out.setdefault(m.group(1).upper(), c["problem_id"])
    return out


def match_problem(text: str, files: list[str], prefixes: dict, folders: dict) -> str | None:
    for f in files:
        m = re.match(r"ledger/([^/]+)\.md$", f)
        if m and m.group(1) not in NOT_PROBLEMS:
            return m.group(1)
    for f in files:
        m = re.match(r"Lab/([A-Za-z0-9_]+)/", f)
        if m and m.group(1) in folders:
            return folders[m.group(1)]
    for tok in re.findall(r"\b([A-Z0-9]{1,6})-\d", text or ""):
        if tok.upper() in prefixes:
            return prefixes[tok.upper()]
    for tok in re.findall(r"\b([A-Z][A-Z0-9]{1,5})\b", text or ""):
        if tok in prefixes:
            return prefixes[tok]
    return None


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", default="build/dashboard")
    ap.add_argument("--offline", action="store_true")
    ap.add_argument("--ref", default="HEAD", help="history to read merged PRs from (run on an up-to-date main checkout)")
    a = ap.parse_args()
    root = Path(git("rev-parse", "--show-toplevel").strip())
    os.chdir(root)
    out = Path(a.out)
    out.mkdir(parents=True, exist_ok=True)

    readme = Path("README.md").read_text()
    rset, rres = readme_folders(readme), readme_results(readme)

    problems, claims = [], []
    for p in sorted(Path("ledger").glob("*.md")):
        if p.stem in NOT_PROBLEMS:
            continue
        row, cl = build_problem(p.stem, p.read_text(), readme_set=rset, readme_res=rres)
        problems.append(row)
        claims.extend(cl)

    work = []
    if not a.offline:
        known = {r["id"] for r in problems}
        prs = gh_get("/pulls?state=open&per_page=100")
        pr_files = {pr["number"]: gh_get(f"/pulls/{pr['number']}/files?per_page=100") for pr in prs}
        # Problems that so far exist only in an open PR.
        for pr in prs:
            for f in pr_files[pr["number"]]:
                m = re.match(r"ledger/([^/]+)\.md$", f["filename"])
                if not m or f["status"] != "added" or m.group(1) in known or m.group(1) in NOT_PROBLEMS:
                    continue
                raw = gh_get(f["contents_url"])
                text = base64.b64decode(raw["content"]).decode()
                row, cl = build_problem(m.group(1), text, readme_set=rset, readme_res=rres, in_review_pr=pr)
                problems.append(row)
                claims.extend(cl)
                known.add(m.group(1))
        prefixes = claim_prefixes(claims)
        folders = {r["lean_folder"]: r["id"] for r in problems if r["lean_folder"]}
        for pr in prs:
            files = [f["filename"] for f in pr_files[pr["number"]]]
            work.append({
                "kind": "Pull request",
                "number": pr["number"],
                "title": pr["title"],
                "state": "Draft" if pr.get("draft") else "Ready for review",
                "problem_id": match_problem(pr["title"], files, prefixes, folders),
                "author": pr["user"]["login"],
                "opened": pr["created_at"][:10],
                "updated": pr["updated_at"][:10],
                "url": pr["html_url"],
                "files": len(files),
            })
        for it in gh_get("/issues?state=open&per_page=100"):
            if "pull_request" in it:
                continue
            work.append({
                "kind": "Issue",
                "number": it["number"],
                "title": it["title"],
                "state": "Open",
                "problem_id": match_problem(it["title"] + " " + (it.get("body") or "")[:400], [], prefixes, folders),
                "author": it["user"]["login"],
                "opened": it["created_at"][:10],
                "updated": it["updated_at"][:10],
                "url": it["html_url"],
                "files": None,
            })
        work.sort(key=lambda r: r["updated"], reverse=True)

    # Merged PRs on main (squash commits titled "... (#NN)").
    prefixes = claim_prefixes(claims)
    folders = {r["lean_folder"]: r["id"] for r in problems if r["lean_folder"]}
    activity = []
    for line in git("log", a.ref, "--format=%H%x09%as%x09%s").splitlines():
        sha, day, subj = line.split("\t", 2)
        m = re.search(r"\(#(\d+)\)\s*$", subj)
        if not m:
            continue
        files = git("show", "--name-only", "--format=", sha).split()
        activity.append({
            "day": day,
            "pr": int(m.group(1)),
            "title": subj[: m.start()].strip(),
            "problem_id": match_problem(subj, files, prefixes, folders),
            "url": f"{WEB}/pull/{m.group(1)}",
        })

    now = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    head = git("rev-parse", "--short", a.ref).strip()
    for name, rows in (("problems", problems), ("claims", claims), ("work", work), ("activity", activity)):
        (out / f"{name}.json").write_text(json.dumps({
            "rows": rows,
            "meta": [
                {"label": "Built", "value": now},
                {"label": f"{a.ref} at", "value": head},
                {"label": "Script", "value": "scripts/dashboard/build_data.py"},
            ],
        }, ensure_ascii=False, indent=1))
    by = {g: sum(r["group"] == g for r in problems) for g in GROUPS}
    print(f"{len(problems)} problems {by}; {len(claims)} claims; {len(work)} open PRs/issues; {len(activity)} merged PRs -> {out}/")
    return 0


if __name__ == "__main__":
    sys.exit(main())
