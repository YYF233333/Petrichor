# Writing and committing

- Other sessions share the working tree and index. Commit only your own files, by path (`git commit -m … -- <paths>`).
- Do not rebase or force-push.
- Write commit `Why:` lines for the same audience as reports.
- Write commit messages in English. A commit that changes only `BACKLOG.md` takes the area `Backlog`. Omit the body when the subject, diff and updated docs already explain the change. The local commit hook checks the format and prints an example (`tools/check_commit_msg.py`).
- A commit that fixes a defect ends with `Found-by:`, saying how the defect was found, and with `Fixes:` and the commit that brought it, when known. The hook lists the values.
- For a recurring problem the next person may not know to look up, put the observed difference and the [Grey](grey.md) entry in the output they use to decide what to do.
