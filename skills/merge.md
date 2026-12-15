# Delivery through merge

After the lead accepts the branch and tells you to continue, merge it into `dev` and push. Switch the shared tree back to `dev` first if the branch was there. Resolve conflicts in the merge.

- Fast-forward if the branch is one commit directly on top of `dev`. Otherwise use `git merge --no-ff`. Use the normal subject format and put measurements in a structured `Perf:` field.
- Before merging, check each branch commit that touches `src/` and lacks `Found-by:`. For a fix, include `Found-by: <how> (<hash>)` in the merge body.
- Add one line per user-visible change under Unreleased in `CHANGELOG.md` with the merge that brings it. Follow the format in its header.
