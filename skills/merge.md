# Delivery through merge

Merge only the accepted commit into the target named by the lead. Resolve conflicts on a candidate first. Recheck the resulting tree. A merge instruction covers local delivery. Push only with authorization for the named remote and branch.

- What is merged has been built and run as merged. `python tools/check_all.py --godot EXE` runs every check on the state of the tree and keeps the result with that tree; `tools/hooks/pre-push` requires this on its listed targets. Check that the workflow actually targets the branch being delivered. A skipped run gives no platform evidence. A report that names a part as missing or not run is a reason to look before the merge, not after it.
- Fast-forward if the branch is one commit directly on top of the target. Otherwise use `git merge --no-ff`. Use the normal subject format and put measurements in a structured `Perf:` field.
- Before merging, check each branch commit that touches `src/` and lacks `Found-by:`. For a fix, include `Found-by: <how> (<hash>)` in the merge body.
- Add one line per user-visible change under Unreleased in `CHANGELOG.md` with the merge that brings it. Follow the format in its header.
