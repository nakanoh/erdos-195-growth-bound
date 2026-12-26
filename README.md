# Growth and counting results for Erdős problem 195

[![Lean verification](https://github.com/nakanoh/erdos-195-growth-bound/actions/workflows/ci.yml/badge.svg)](https://github.com/nakanoh/erdos-195-growth-bound/actions/workflows/ci.yml)

**Hirofumi Nakano** · Lean 4.36.0 · Mathlib v4.36.0 · Apache-2.0

This repository presents new partial results on [Erdős problem 195](https://www.erdosproblems.com/195).
The central bound is $25/37$. Both the mathematical proofs and the Lean
formalization were developed with AI assistance. The statements and proof
outline are below. The complete proofs are in [Solution.lean](Solution.lean)
and its imports.

Let $a$ be a bijection from the natural numbers, starting at zero, to the integers.
Four strictly increasing indices must select four values in arithmetic progression
for an occurrence to count. Either sign of the difference is allowed. The indices
need not be equally spaced. Injectivity excludes constant progressions.

The results leave open whether any permutation avoids all four-term progressions.
Compilation certifies the statements given here. It does not settle priority.

## The statements

Write $L(t)$ for the first index $n$ with $|a_n|\ge t$ and $P_t$ for the values
at indices strictly below $L(t)$. Thus $P_t$ has $L(t)$ elements in $(-t,t)$.
The last position needed to cover a whole interval is a different statistic.

**A.** If the order avoids four-term progressions, then for every $N$ some
$n\ge N$ satisfies $37|a_n|>25n$. In particular the extended-real limsup of
$|a_n|/n$ is at least $25/37$. The limsup proof uses positive indices and
permits an infinite upper limit. If $37|a_n|\le25n$ eventually,
absolute common differences of four-term progressions are unbounded.
In fact the conclusion of C then holds at every sufficiently large scale.

**B.** Fix integers $m\ge1$ and $s\ge0$. Assume $2L(t)\ge3t+s$ at every
integer $m\le t\le6m$. There are at least
$(1+\lceil s/2\rceil)(s+1)$ distinct ordered quadruples with all absolute values
below $10m$ and absolute step in $[m,4m)$. The ceiling is natural division
of $s+1$ by two. This is a bound on values. There is no upper bound on indices.
At $s=0$, avoidance forces $3|a_n|>2n$ arbitrarily far out.
For $0<C<2/3$ and $|a_n|\le Cn$ eventually, the count is at least $cm^2$
for all large $m$, for some $c>0$. The proof takes $c=(2/C-3)^2/2$.

**C.** For $M\ge1$, assume $25L(t)\ge37t$ throughout the integer interval
$[500M,30000M]$. There is a progression of absolute step at least $500M$
with all absolute values below $50000M$.

## Proof guide

For a magnitude $b$ with both signs in $P_{2b}$, take $w\in P_b$ and set
$p=b$ if $w\le0$, and $p=-b$ otherwise. The candidate values are
$w,p,2p-w,3p-2w$. Membership of the third value in $P_{3b}$ forces
the order of the four occurrences. The map from $w$ to the third value
is injective. In B, each failed sign pair or failed third value uses a
different missing value in the corresponding count. The first two terms
recover the pair $(b,w)$, proving distinctness.

For C, suppose there is no progression in the required box. Let $H(b)$
count the integers of $[-2b,2b]$ missing from $P_{3b}$. Remove zero from
$P_b$ before counting the third values outside that central interval. The
cardinality estimate gives $H(b)+L(b)+L(3b)\le6b$, including $L(b)=0$.
This yields $25H(b)\le2b$ for the early pairs in the required range.

If an early pair occurs in $[500M,2600M]$, successive sign pairs and a
signed first term can be selected by excluding missing values. Otherwise
fold the negative outer half of each prefix onto the positive side.
The absence of early pairs makes this folding injective. There are at most
$t/50$ empty slots in the folded interval, allowing the selection of three
magnitudes. Two signs agree, producing the four terms. All finite thresholds,
rounding and exclusions use exact natural or integer arithmetic.
Finally, every fixed finite prefix lies inside a sufficiently large interval.
Taking first exits in the violating windows proves the infinite claims.

## Lean declarations

Every declaration in this table is in the namespace `Erdos195`.
The twelve names are exactly the comparison targets in `comparator.json`.

| Result | Declarations |
| --- | --- |
| A | `claim_A`, `claim_A_limsup`, `claim_A_large_steps`, `claim_A_all_scales`, `claim_A_forces` |
| B | `claim_B`, `two_thirds_finite`, `two_thirds`, `two_thirds_limsup`, `claim_B_quadratic` |
| C | `claim_C`, `claim_C_obstruction` |

The source of the three AP definitions is the [Formal Conjectures AP file](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean).
They are the definitions used by the [problem statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/195.lean).
The two modules define the same names. Import only one of them per Lean session.
When integrating directly into a Formal Conjectures checkout, the three local
copies would have to be replaced by the corresponding upstream import.

## Reproduce the checks

This project pins Lean 4.36.0 and Mathlib v4.36.0 at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Use a release installation
of Lean with Lake and the pinned dependencies. At the project root, run

```sh
lake exe cache get
lake build Milestone1
lake build
lake env lean -DwarningAsError=true Audit.lean
bash verification/recheck.sh
```

The last command additionally needs Bash, Python 3, and the Linux Lean 4.36 tools.
It exports each side, invokes the Lake comparison and axiom checks directly,
then runs `leanchecker` and `con-ron` on the selected Solution declarations.
The entire exported dependency closure is checked. Temporary exports are deleted.
For textual comparison against a local Formal Conjectures checkout, run
`python3 verification/check_sources.py /path/to/formal-conjectures`.

The recorded local build started with no project build artifacts and reused
cached Mathlib dependencies. The manifest contains standard Git pins.
The [verification directory](verification/) contains the build log, the
Solution axiom report and the export comparison and replay results.

### Source layout

| File | Lines | Contents |
| --- | ---: | --- |
| Definitions.lean | 103 | AP definitions, first exits, prefixes, Hit and InBox |
| Bridge.lean | 38 | From ordered values to the AP list and large exit indices |
| Seed.lean | 84 | Counting missing values and constructing four terms |
| Limits.lean | 38 | Passage from strict integer growth to the extended-real limsup |
| Milestone1.lean | 154 | B and the two-thirds theorems |
| Quadratic.lean | 62 | Quadratic counting corollary for a real growth coefficient |
| Holes.lean | 64 | Two additive bounds on missing values |
| Early.lean | 121 | Early-pair case of C |
| Late.lean | 190 | No-early-pair case of C |
| Solution.lean | 95 | C and A |
| Challenge.lean | 135 | Independent Mathlib-only statements of the 12 targets |
| Audit.lean | 42 | Axiom queries for all 38 public theorems |
| verification/Compare.lean | 35 | Comparison of Lean exports with the Lake API |

The solution totals 949 lines. It imports no part of the statement module.
The 12 theorem declarations in Challenge each have an intentional `sorry`.
The warning for these placeholders is disabled only within that section.
The short existence lemma is needed to define the first exit with `Nat.find`.
Solution and all its supporting proof files are free of placeholders and
native decision procedures. Lean warnings are treated as errors.

### Verification and provenance

[GitHub Actions](https://github.com/nakanoh/erdos-195-growth-bound/actions/workflows/ci.yml)
checks both modules, compares the twelve types and replays the Solution
proofs. The local comparison uses Lean 4.36's `Lake.Check.compareAt`
and `Lake.Check.checkAxioms` on Lean exports. Only Solution is subject
to the proof audit. Its proof terms are replayed with both `leanchecker`
and `con-ron`. To run the standard sandboxed comparison separately on
Linux with Bubblewrap support, use `lake comparator`.

The comparison configuration and [formalization metadata](formalization.yaml)
are provided for review. No registry acceptance or independent human review
is claimed.

For context, [Geneson](https://arxiv.org/abs/1803.06334) and
[Adenwalla](https://arxiv.org/abs/2211.04451) study longer progressions.
The [rank-growth project](https://github.com/rolottr/erdos-195-rank-growth)
uses the last position required to cover an interval. The estimates here
use the first position outside an open interval.
