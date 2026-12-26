"""Check local sources. An optional Formal Conjectures checkout adds an upstream comparison."""
import argparse
import hashlib
import json
from pathlib import Path
import re

AP_NAMES = ("List.IsAPOfLengthWith", "List.IsAPOfLength", "HasMonotoneAP")
TARGETS = {
    "claim_B", "two_thirds_finite", "two_thirds", "two_thirds_limsup",
    "claim_B_quadratic", "claim_C", "claim_C_obstruction", "claim_A",
    "claim_A_limsup", "claim_A_all_scales", "claim_A_large_steps", "claim_A_forces",
}
FORBIDDEN = re.compile(r"\b(?:sorry|sorryAx|admit|native_decide|axiom|unsafe|trustCompiler|ofReduceBool)\b")


def require(ok, message):
    if not ok:
        raise SystemExit(message)


def extract(path, name):
    data = path.read_bytes()
    marker = b"\ndef " + name.encode() + b" "
    require(data.count(marker) == 1, f"{path}: expected one definition of {name}")
    start = data.index(marker) + 1
    return data[start:data.index(b"\n\n", start)].removesuffix(b"\nend")


def check_definitions(repo):
    challenge, definitions = Path("Challenge.lean"), Path("Definitions.lean")
    for path in (challenge, definitions):
        require("variable {α : Type*} [AddCommMonoid α]" in path.read_text(),
                f"{path}: unexpected AP parameters")
    reference = definitions
    if repo is not None:
        reference = repo / "FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean"
        fc = repo / "FormalConjectures/ErdosProblems/195.lean"
        for path in (reference, fc):
            print(path.name, "SHA-256", hashlib.sha256(path.read_bytes()).hexdigest())
        statement = fc.read_text()
        require("HasMonotoneAP f k" in statement and "ℕ ≃ ℤ" in statement,
                "Unexpected upstream formulation of problem 195")
    else:
        print("Comparing local copies only. No upstream checkout supplied.")
    for name in AP_NAMES:
        expected = extract(reference, name)
        for path in (challenge, definitions):
            if path != reference:
                require(extract(path, name) == expected, f"{path}: {name} differs from {reference}")
                print(f"{path} matches {reference.name} for {name} (bytes)")


def check_challenge(src):
    # Only the exact one-line option and final proof tokens are exempt from the scan.
    src = re.sub(r"^set_option warn\.sorry false[ \t]*$", "", src, count=1, flags=re.M)
    names = []
    for decl in re.finditer(r"^theorem[ \t]+(\w+)\b[^\n]*(?:\n[ \t]+[^\n]*)*", src, re.M):
        name = decl[1]
        body = decl[0].partition(":=")[2]
        require(re.fullmatch(r"\s*by\s+sorry\s*", body), f"Challenge: unexpected proof of {name}")
        names.append(name)
    require(len(names) == len(TARGETS) and set(names) == TARGETS,
            "Challenge must have exactly one placeholder for each of the 12 target theorems")
    require(len(re.findall(r"\bsorry\b", src)) == len(TARGETS),
            "Unexpected additional placeholder in Challenge")
    print(f"Challenge: {len(names)} target statements with intentional placeholders")
    return re.sub(r":=\s*by\s+sorry\b", ":=", src)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("checkout", type=Path, nargs="?")
    args = parser.parse_args()
    config = json.loads(Path("comparator.json").read_text())
    targets = config["theorem_names"]
    require(len(targets) == len(TARGETS) and set(targets) == {"Erdos195." + t for t in TARGETS},
            "Unexpected comparator target list")
    check_definitions(args.checkout)
    paths = sorted(Path(".").glob("*.lean")) + sorted(Path("verification").glob("*.lean"))
    lines = 0
    for path in paths:
        src = path.read_text()
        lines += len(src.splitlines())
        require(re.search(r"^module$", src, re.M), f"{path}: missing module declaration")
        if path == Path("Challenge.lean"):
            src = check_challenge(src)
        match = FORBIDDEN.search(src)
        if match:
            raise SystemExit(f"{path}: disallowed token {match[0]!r}")
    print(f"Scanned {len(paths)} Lean files, {lines} lines. No disallowed tokens found.")


if __name__ == "__main__":
    main()
