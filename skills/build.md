# Builds and test runs

Use [setup](../docs/getting-started.zh.md) and `scons -h` for build options. Close the editor before replacing the extension. Before allocating a parallel job, check available space **on the build machine**, including its cache volume. A slot owns one checkout and its writable outputs. Serialize writers, queued syncs and builds there. Preserve active caches. Clean up the job's own scratch copies after saving the evidence. Never hard-link a library that a later build can overwrite.

## First relevant checkpoint

| Changed boundary | Observe |
|---|---|
| Agent instructions, entry points or runners | `python -B tools/check_context.py --staged` and `python -B -m unittest discover -s tests/tools -v`. Check the delivered brief in a clean checkout. |
| Lean, generated bindings or native code | `scons library` builds the extension and Lean library. Up to 16 jobs, `-jN` to limit. [Test bindings](../tools/test-bindings.json) must include parameter and return types. Use `build_profile=` for all bindings. |
| API version or row generator | Alternate API versions in one tree. After each build, run `python tests/core-e/generated.py <selected-api.json> <build-directory>` against the two emitted tables. This checks freshness, sharing the generation rule. |
| First scan, restart or project loading | `python tests/exec/cold.py EXE` then `python tests/editor/run.py EXE --build --project fps`. Check which scripts were generated and actually loaded. Label modified projects separately. |
| Export, callbacks or teardown | `python tests/exec/source.py EXE --only export` checks packs with the editor. On Linux also build `scons library target=template_debug` and run `python tests/exec/source.py EXE --only export --linux-template debug FILE` with the matching engine template. Repeat for `release`. Record business output, faults, resource warnings and exit separately. |

## Candidate

Run `python tools/check_all.py --godot EXE` on the combined tree. Keep the folder with `result.json`, step logs and case states. A partial run (`--only compiler-tests,syntax-check,front-check` for example) can reuse old binaries and generated samples. Include the necessary build steps for handoff. A partial run returns 1 even with no failures. A failed prerequisite returns 2.

With an existing red baseline, add `--against PREVIOUS_RUN --fail-on-regression`. In this mode 0 means no additions in comparable results, 3 means new failures or observations, 2 means comparison unavailable. Compare the common steps explicitly if the old run lacks a new step. Read `changes.txt` against the inputs, and check new steps separately. `--verify COMMIT` still requires a complete passing run.

Parallel groups default to four projects or compiler processes each, up to 16 for compiler tests alone. Set `PETRICHOR_TEST_JOBS=1` for serial work within each group. Keep each platform, template and CI job separate. Report unrun targets explicitly.
