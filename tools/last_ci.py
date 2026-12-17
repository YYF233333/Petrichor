"""Before a push: says so if CI last failed on a branch being pushed to.

Git runs it as the pre-push hook (tools/hooks/pre-push), with the remote's
name and URL as arguments and a line for each pushed ref on stdin. It only
tells, and the push goes on. It says nothing without gh, without an answer
from GitHub in time, or for a remote elsewhere.
"""

import json
import re
import subprocess
import sys

DECIDED = ("success", "failure", "timed_out", "startup_failure")


def gh(*arguments):
    return json.loads(subprocess.run(["gh", *arguments], capture_output=True, encoding="utf-8", timeout=10, check=True).stdout)


def last_failures(runs):
    """Of the runs of a branch, newest first: each workflow's last run that
    came to a result, where that is not success. A run that a later push
    cancelled says nothing of its commit."""
    last = {}
    for run in runs:
        if run["conclusion"] in DECIDED:
            last.setdefault(run["workflowName"], run)
    return [run for run in last.values() if run["conclusion"] != "success"]


def main():
    repository = re.search(r"github\.com[:/]([^/]+/[^/]+?)(?:\.git)?/?$", sys.argv[2] if len(sys.argv) > 2 else "")
    if not repository:
        return
    for line in sys.stdin:
        local, _, remote, _ = line.split()
        if local == "(delete)" or not remote.startswith("refs/heads/"):
            continue
        branch = remote.removeprefix("refs/heads/")
        runs = gh("run", "list", "--repo", repository[1], "--branch", branch, "--limit", "20", "--json", "databaseId,headSha,conclusion,workflowName,url")
        for run in last_failures(runs):
            jobs = gh("run", "view", str(run["databaseId"]), "--repo", repository[1], "--json", "jobs")["jobs"]
            failed = ", ".join(job["name"] for job in jobs if job["conclusion"] in DECIDED[1:])
            print(f"{run['workflowName']} failed on {branch} at {run['headSha'][:8]} ({failed}): {run['url']}\nSee grey/GREY-0004/README.md", file=sys.stderr)


try:
    main()
except (OSError, ValueError, KeyError, subprocess.SubprocessError):
    pass
