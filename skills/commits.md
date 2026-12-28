# Writing and committing

Enable the repository hooks in a new clone with `git config --local core.hooksPath tools/hooks` and install the prerequisites in [setup](../docs/getting-started.zh.md). Relative paths use the hooks in the worktree making the commit. Changes to agent routes and Grey references are checked against the staged tree, even for a deletion.

- Other sessions share the working tree and index. Commit only your own files, by path (`git commit -m … -- <paths>`).
- Do not rebase or force-push.
- Write commit `Why:` lines for the same audience as reports.
- Write commit messages in English. A commit that changes only `BACKLOG.md` takes the area `Backlog`. Omit the body when the subject, diff and updated docs already explain the change. The local commit hook checks the format and prints an example (`tools/check_commit_msg.py`).
- A commit that makes a choice the facts leave open writes a `Why: Choice: …` line (`Why: Taste: …` when taste decided) that ends with `Reopen if …` and the evidence that would reopen it (principle E3.4). The commit message is the only record of that condition (principle E2.1); `git log --grep=Reopen` lists them.
- A commit that fixes a defect ends with `Found-by:`, saying how the defect was found, and with `Fixes:` and the commit that brought it, when known. The hook lists the values.
- A commit that removes or replaces an item in `BACKLOG.md` records where each retired item went with `Settled: <commit|tracked-path|owner MM-DD> (<item>)`.
- For a recurring problem the next person may not know to look up, put the observed difference and the [Grey](grey.md) entry in the output they use to decide what to do.
