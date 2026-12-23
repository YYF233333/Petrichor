# Delivery through merge

After the lead accepts the branch and tells you to continue, merge it into `dev` and push. Switch the shared tree back to `dev` first if the branch was there. Resolve conflicts in the merge.

- What is merged has been built and run as merged. `python tools/check_all.py --godot EXE` runs every check on the state of the tree and keeps the result with that tree; the push of a main line asks for it. A report that names a part as missing or not run is a reason to look before the merge, not after it.
- Fast-forward if the branch is one commit directly on top of `dev`. Otherwise use `git merge --no-ff`. Use the normal subject format and put measurements in a structured `Perf:` field.
- Before merging, check each branch commit that touches `src/` and lacks `Found-by:`. For a fix, include `Found-by: <how> (<hash>)` in the merge body.
- Add one line per user-visible change under Unreleased in `CHANGELOG.md` with the merge that brings it. Follow the format in its header.
