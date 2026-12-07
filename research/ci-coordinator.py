"""Bounded repository CI coordinator. No mathematical/AI claims."""
import datetime as dt
import json
import os
import subprocess
from pathlib import Path
from urllib.parse import urlencode, quote

repo=os.environ["GITHUB_REPOSITORY"]
summary=Path(os.environ["GITHUB_STEP_SUMMARY"])
cfg_path="research/ci-coordinator.json"
cfg=json.loads(Path(cfg_path).read_text())
workflow="research-coordinator.yml"

def api(path, params=None, method="GET", fields=None):
    cmd=["gh","api","--method",method,f"repos/{repo}/{path}"]
    if params:
        cmd[-1]+="?"+urlencode(params)
    for k,v in (fields or {}).items():
        cmd+=["-f",f"{k}={v}"]
    result=subprocess.run(cmd,check=True,capture_output=True,text=True,timeout=30)
    return json.loads(result.stdout) if result.stdout.strip() else None

def report(lines):
    with summary.open("a") as out:
        out.write("\n".join(lines)+"\n")

def stop(reason):
    report(["## Coordinator stopped",reason])
    try:
        api(f"actions/workflows/{workflow}/disable",method="PUT")
    except (subprocess.SubprocessError,ValueError) as ex:
        # Fail closed: the expiry guard still prevents any dispatch.
        report(["Automatic workflow disabling was not confirmed. Disable it in Actions.",str(ex)])
        raise

if os.environ.get("STOP_REQUESTED","false").lower()=="true":
    stop("Manual stop requested.")
    raise SystemExit(0)

commits=api("commits",{"sha":"main","path":cfg_path,"per_page":1})
if not commits:
    raise RuntimeError("Cannot establish a lease; no dispatch authorized")
created=dt.datetime.fromisoformat(commits[0]["commit"]["committer"]["date"].replace("Z","+00:00"))
now=dt.datetime.now(dt.timezone.utc)
expiry=created+dt.timedelta(hours=min(cfg["lease_hours"],8))
if now>=expiry:
    stop("The eight-hour safety lease has expired; no further candidate builds will be started.")
    raise SystemExit(0)

recent=api("actions/runs",{"per_page":100})["workflow_runs"]
active=[r for r in recent if r["status"]!="completed" and not r["path"].startswith(".github/workflows/"+workflow)]
# No expensive duplicate runs and no retries of deterministic failures.
lines=["## Pinned research queue",f"Lease ends: {expiry.isoformat()}",
       f"Other active repository workflows: {len(active)}",
       "| Branch | SHA | State | Run |","|---|---|---|---|"]
waiting=False
launched=0
for item in cfg["queue"]:
    branch=item["branch"]
    sha=item["sha"]
    ref=api("git/ref/heads/"+quote(branch,safe=""))
    current=ref["object"]["sha"]
    matches=api("actions/runs",{"branch":branch,"head_sha":sha,"per_page":30})["workflow_runs"]
    matches=[r for r in matches if r["path"].startswith(".github/workflows/"+item["workflow"])]
    if matches:
        run=matches[0]
        state=run["conclusion"] if run["status"]=="completed" else run["status"]
        lines.append(f"| {branch} | {sha[:12]} | {state} | [run {run['id']}]({run['html_url']}) |")
        waiting |= run["status"]!="completed"
        continue
    if current!=sha:
        lines.append(f"| {branch} | {sha[:12]} | Head changed; human/agent review needed | — |")
        continue
    if item["dispatch_if_missing"] and len(active)+launched<cfg["max_active_research_runs"] and launched<min(1,cfg["max_new_dispatches_per_tick"]):
        api(f"actions/workflows/{item['workflow']}/dispatches",method="POST",fields={"ref":branch})
        launched+=1
        waiting=True
        lines.append(f"| {branch} | {sha[:12]} | Dispatched once | — |")
    else:
        waiting |= item["dispatch_if_missing"]
        lines.append(f"| {branch} | {sha[:12]} | Awaiting capacity or manual dispatch | — |")

lines.extend(["","## Assigned Copilot issues"])
for number in cfg["copilot_issues"]:
    issue=api(f"issues/{number}")
    users=", ".join(a["login"] for a in issue.get("assignees",[])) or "unassigned"
    lines.append(f"- [#{number}]({issue['html_url']}): {issue['state']}; assigned: {users}")
    waiting |= issue["state"]!="closed"

prs=api("pulls",{"state":"open","per_page":30,"sort":"updated","direction":"desc"})
lines.extend(["","## Open Copilot PRs (review only, never auto-merged)"])
for pr in prs:
    if pr["head"]["ref"].startswith("copilot/"):
        lines.append(f"- [#{pr['number']}]({pr['html_url']}): {pr['head']['ref']} @ {pr['head']['sha'][:12]}; draft={pr['draft']}")
lines.extend(["","Terminal failed runs require actual diagnosis and a new reviewed patch. No retry loop."])
report(lines)
if not waiting:
    stop("All pinned candidates and tracked issues are terminal.")
