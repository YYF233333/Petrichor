# Writing for GDScript users

In user docs and release notes, name the concrete construct, condition and observable behavior before and after the change, without vague summaries. Use terms GDScript users know without reading the implementation.

Before pushing a guide, read it once as a Godot developer who has never seen Petrichor.

## Releases

- Write an announcement only for a release whose plan calls for one. Build it around what users can now do, and leave the full list of changes to the CHANGELOG. Put mechanism details in `<details>` or `docs/`, and leave out internal names.
- The body of a GitHub release with an announcement is the English text without its H1, a `---`, and the Chinese text without its H1 inside `<details><summary>中文</summary>`. It links the CHANGELOG instead of repeating the entry. The Chinese part has its own link labels, such as `[install-zh]`.
- The body of a release without an announcement is one summary paragraph, the CHANGELOG entry and an upgrade line.
- Read the previous release's body in full before writing one.
- The owner reads and edits the generated English editions before the release is merged into `main`. The lead reviews those edits against a copy from before them.
- Promise no release date or interval. List what is planned next, in order.
- After a release, update the current version and the roadmap in `README.md` and `docs/status.zh.md`.
