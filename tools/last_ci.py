"""Before a push: says so if CI last failed on a branch being pushed to.

Git runs it as the pre-push hook (tools/hooks/pre-push), with the remote's
name and URL as arguments and a line for each pushed ref on stdin. It only
tells, and the push goes on. Without an answer from GitHub in time it says
that it does not know. It says nothing for a remote elsewhere.
"""

import json
import re
import subprocess
import sys

DECIDED = ("success", "failure", "timed_out", "startup_failure")
LIMIT = 10


class NoAnswer(Exception):
    """GitHub has not said how CI ended, for the reason given."""


def gh(*arguments):
    try:
        return json.loads(subprocess.run(["gh", *arguments], capture_output=True, encoding="utf-8", timeout=LIMIT, check=True).stdout)
    except subprocess.TimeoutExpired:
        raise NoAnswer(f"gh took over {LIMIT} s") from None
    except subprocess.CalledProcessError as problem:
        raise NoAnswer(" ".join(problem.stderr.split())[:200] or f"gh ended with {problem.returncode}") from None
    except (OSError, ValueError) as problem:
        raise NoAnswer(f"gh: {problem}") from None


def last_failures(runs):
    """Of the runs of a branch, newest first: each workflow's last run that
    came to a result, where that is not success. A run that a later push
    cancelled says nothing of its commit."""
    last = {}
    for run in runs:
        if run["conclusion"] in DECIDED:
            last.setdefault(run["workflowName"], run)
    return [run for run in last.values() if run["conclusion"] != "success"]


def failures(*selection):
    """last_failures() of the runs that `gh run list` has for these options. Raises NoAnswer."""
    return last_failures(gh("run", "list", *selection, "--json", "databaseId,headSha,conclusion,workflowName,url"))


def failed_jobs(repository, run):
    try:
        jobs = gh("run", "view", str(run["databaseId"]), "--repo", repository, "--json", "jobs")["jobs"]
    except NoAnswer:
        return "jobs unknown"
    return ", ".join(job["name"] for job in jobs if job["conclusion"] in DECIDED[1:])


def on_github(url):
    """OWNER/NAME of a repository on GitHub, None for one elsewhere."""
    found = re.search(r"github\.com[:/]([^/]+/[^/]+?)(?:\.git)?/?$", url)
    return found and found[1]


def main():
    repository = on_github(sys.argv[2] if len(sys.argv) > 2 else "")
    if not repository:
        return
    for local, _, remote, _ in filter(None, map(str.split, sys.stdin)):
        if local == "(delete)" or not remote.startswith("refs/heads/"):
            continue
        branch = remote.removeprefix("refs/heads/")
        try:
            failed = failures("--repo", repository, "--branch", branch, "--limit", "20")
        except NoAnswer as problem:
            print(f"Cannot tell how CI last ended on {branch}: {problem}", file=sys.stderr)
            return
        for run in failed:
            print(f"{run['workflowName']} failed on {branch} at {run['headSha'][:8]} ({failed_jobs(repository, run)}): {run['url']}\nSee grey/GREY-0004/README.md", file=sys.stderr)


if __name__ == "__main__":
    main()
