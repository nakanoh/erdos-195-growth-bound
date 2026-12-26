module

public import Milestone1
public import Quadratic
public import Holes
public import Early
public import Late

/-! Claims C and A. All finite estimates and the two growth conditions
use only integers and natural numbers. The extended real line is used
for the two limsup statements. -/

@[expose] public section

namespace Erdos195

/-- The central holes consume at most two twenty-fifths of b.
The additive bound in holes_bound also works when L(b) is zero. -/
theorem holes_estimate (a : ℕ ≃ ℤ) (M : ℕ) (hM : 1 ≤ M)
    (hL : ∀ t : ℕ, 500*M ≤ t → t ≤ 30000*M → 37*t ≤ 25 * L a t)
    (hn : ¬ Hit a (500*M) (50000*M)) (b : ℕ) (hb : 500*M ≤ b) (hu : b ≤ 10000*M)
    (he : Early a b) : 25 * (holes a b).card ≤ 2*b := by
  have h := holes_bound a b (500*M) (50000*M) (by omega) hb (by omega) he hn
  have h₁ := hL b hb (by omega)
  have h₃ := hL (3*b) (by omega) (by omega)
  omega

/-- Claim C. At a fixed scale, the prefix length bound forces a progression
with absolute difference at least 500M and all absolute values below 50000M. -/
theorem claim_C (a : ℕ ≃ ℤ) (M : ℕ) (hM : 1 ≤ M)
    (hL : ∀ t : ℕ, 500*M ≤ t → t ≤ 30000*M → 37*t ≤ 25 * L a t) :
    Hit a (500*M) (50000*M) := by
  by_contra hn
  apply hn
  by_cases h : ∃ b : ℕ, 500*M ≤ b ∧ b ≤ 2600*M ∧ Early a b
  · obtain ⟨b, hb, hu, he⟩ := h
    exact earlyBranch a M hM (holes_estimate a M hM hL hn) b hb hu he
  · exact lateBranch a M hM hL (fun b hb hu he => h ⟨b, hb, hu, he⟩)

/-- An avoiding order must violate the prefix bound in every scale window. -/
theorem claim_C_obstruction (a : ℕ ≃ ℤ) (hno : ¬ HasMonotoneAP a 4)
    (M : ℕ) (hM : 1 ≤ M) :
    ∃ t : ℕ, 500*M ≤ t ∧ t ≤ 30000*M ∧ 25 * L a t < 37*t := by
  by_contra! hL
  exact hno (hit_hasMonotoneAP (claim_C a M hM hL))

/-- Claim A, in integers. The strict inequality holds arbitrarily far out. -/
theorem claim_A (a : ℕ ≃ ℤ) (hno : ¬ HasMonotoneAP a 4) :
    ∀ N : ℕ, ∃ n ≥ N, 37 * |a n| > 25 * (n : ℤ) := by
  intro N
  obtain ⟨M, hM, hl⟩ := exits_late a N
  obtain ⟨t, ht, _, h⟩ := claim_C_obstruction a hno M hM
  refine ⟨L a t, hl t (by omega), ?_⟩
  have hexit := exit_bound a t
  rw [Int.abs_eq_natAbs]
  omega

/-- Claim A, allowing the limsup to be infinite. -/
theorem claim_A_limsup (a : ℕ ≃ ℤ) (hno : ¬ HasMonotoneAP a 4) :
    (25 : EReal) / 37 ≤
      Filter.limsup (fun n : ℕ => (((|a n| : ℤ) : ℝ) : EReal) / (n : EReal)) Filter.atTop :=
  limsup_of_growth a (claim_A a hno)

/-- In fact, under the eventual growth bound, claim C applies at every
sufficiently large scale. -/
theorem claim_A_all_scales (a : ℕ ≃ ℤ)
    (hg : ∃ N : ℕ, ∀ n ≥ N, 37 * |a n| ≤ 25 * (n : ℤ)) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, Hit a (500*M) (50000*M) := by
  obtain ⟨N, hg⟩ := hg
  obtain ⟨M₀, hm, hl⟩ := exits_late a N
  refine ⟨M₀, fun M hM => claim_C a M (hm.trans hM) ?_⟩
  intro t ht _
  have hexit := exit_bound a t
  have h := hg (L a t) (hl t (by omega))
  rw [Int.abs_eq_natAbs] at h
  omega

/-- Claim A, unbounded absolute common differences, in the original list language. -/
theorem claim_A_large_steps (a : ℕ ≃ ℤ)
    (hg : ∃ N : ℕ, ∀ n ≥ N, 37 * |a n| ≤ 25 * (n : ℤ)) :
    ∀ K : ℕ, ∃ (l : List ℕ) (x d : ℤ), l.Pairwise (· < ·) ∧
      (l.map a).IsAPOfLengthWith 4 x d ∧ K < d.natAbs := by
  intro K
  obtain ⟨M, hM⟩ := claim_A_all_scales a hg
  obtain ⟨l, x, d, ho, hap, hd⟩ := hit_witness (hM (M + K + 1) (by omega))
  exact ⟨l, x, d, ho, hap, by omega⟩

/-- The resulting existential statement using HasMonotoneAP verbatim. -/
theorem claim_A_forces (a : ℕ ≃ ℤ)
    (hg : ∃ N : ℕ, ∀ n ≥ N, 37 * |a n| ≤ 25 * (n : ℤ)) :
    HasMonotoneAP a 4 := by
  obtain ⟨l, x, d, ho, hap, _⟩ := claim_A_large_steps a hg 0
  exact ⟨l, ⟨x, d, hap⟩, ho⟩

end Erdos195
