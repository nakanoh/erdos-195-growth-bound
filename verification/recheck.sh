#!/usr/bin/env bash
# Run from the repository root after lake build with the Lean 4.36 toolchain.
# Challenge supplies statements. Only Solution supplies proofs for replay.
set -euo pipefail
tmp="$(mktemp -d)"
trap 'rm -rf "$tmp"' EXIT
python3 verification/check_sources.py
lake env lean -DwarningAsError=true Audit.lean > "$tmp/solution-axioms"
python3 - "$tmp/solution-axioms" <<'PY'
import json, pathlib, re, sys

j = json.loads(pathlib.Path("comparator.json").read_text())
allowed = {"propext", "Classical.choice", "Quot.sound"}
if (sorted(j["permitted_axioms"]) != sorted(allowed)
        or j["challenge_module"] != "Challenge" or j["solution_module"] != "Solution"
        or j.get("definition_names")):
    sys.exit("Unexpected comparator configuration")
results = {}
for line in pathlib.Path(sys.argv[1]).read_text().splitlines():
    match = re.fullmatch(r"'([^']+)' depends on axioms: \[([^\]]*)\]", line)
    if not match:
        sys.exit(f"Unexpected axiom report line: {line}")
    name, deps = match.groups()
    deps = set(deps.split(", ")) if deps else set()
    if name in results or not deps <= allowed:
        sys.exit(f"Duplicate theorem or unapproved dependency: {line}")
    results[name] = deps
queries = re.findall(r"^#print axioms (\S+)$", pathlib.Path("Audit.lean").read_text(), re.M)
if len(queries) != 38 or list(results) != queries:
    sys.exit("Incomplete Solution axiom report")
for name in j["theorem_names"]:
    if results.get(name) != allowed:
        sys.exit(f"Missing or unexpected Solution axiom report for {name}")
print(f"Solution passed the axiom audit for {len(results)} public theorems.")
PY
targets="$(python3 -c 'import json; print(" ".join(json.load(open("comparator.json"))["theorem_names"]))')"
primitives='Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam'
for mod in Challenge Solution; do
  lake env leanexport "$mod" -- Quot Quot.mk Quot.lift Quot.ind $targets \
    propext Classical.choice Quot.sound $primitives > "$tmp/$mod.ndjson"
done
lake env lean -DwarningAsError=true -c "$tmp/Compare.c" verification/Compare.lean
lake env leanc -o "$tmp/check-export" "$tmp/Compare.c" -lLake -lLeanExport
"$tmp/check-export" "$tmp/Challenge.ndjson" "$tmp/Solution.ndjson"
lake env leanchecker --silent --from-export "$tmp/Solution.ndjson"
echo "leanchecker accepted Solution."
lake env con-ron "$tmp/Solution.ndjson"
echo "con-ron accepted Solution."
