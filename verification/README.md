# Verification record

The local build started with no project build artifacts and used cached
dependencies. The root lakefile treats warnings as errors. Only the 12
statement placeholders in Challenge have a scoped warning exemption.

| File | Check |
| --- | --- |
| versions.log | Lean, Lake and the Mathlib toolchain |
| build.log | Default build of Solution and Challenge |
| axioms.log | The 38 queries in Audit.lean against Solution |
| source-check.log | Byte comparisons against the upstream AP definitions and a source scan |
| replay.log | Comparison of all twelve statements, Solution audit and both kernel checks |

Run `bash verification/recheck.sh` from the root after `lake build`. The source
check requires exactly the twelve agreed placeholders in Challenge and
rejects any in the solution. CI compares the local AP definitions with
each other. To include the upstream text, run
`python3 verification/check_sources.py /path/to/formal-conjectures`.
The upstream hashes are recorded in source-check.log.

The comparison uses Lake.Check.compareAt on both exports with the Lean 4.36
primitive targets. Lake.Check.checkAxioms then checks Solution only, with
exactly propext, Classical.choice and Quot.sound permitted. The two kernel
replays cover the dependency closure of the twelve named Solution theorems.
These checks do not require the nested Bubblewrap sandbox of the standard
comparator CLI.
