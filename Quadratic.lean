module

public import Milestone1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A uniform growth bound strictly below two thirds supplies linear slack
in the exit times and hence a quadratic count in every sufficiently large box. -/

@[expose] public section

namespace Erdos195

/-- The two integer factors from Claim B absorb the rounding of the slack. -/
private theorem floor_count (x : ℝ) (hx : 0 ≤ x) (s k : ℕ) (hs : s = ⌊x⌋₊)
    (hk : (1 + (s+1)/2) * (s+1) ≤ k) : x^2 / 2 ≤ (k : ℝ) := by
  have h₁ : x ≤ ((s+1 : ℕ) : ℝ) := by
    rw [hs, Nat.cast_add, Nat.cast_one]
    exact (Nat.lt_floor_add_one x).le
  have h₂ : (s+1)^2 ≤ 2*k := by
    calc
      _ = (s+1) * (s+1) := sq _
      _ ≤ (2 * (1 + (s+1)/2)) * (s+1) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ 2*k := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hk
  have h₃ : ((s+1 : ℕ) : ℝ)^2 ≤ 2*(k : ℝ) := by exact_mod_cast h₂
  have h₄ := ((sq_le_sq₀ hx (Nat.cast_nonneg _)).mpr h₁).trans h₃
  linarith only [h₄]

/-- With eventual growth at most C below two thirds, every sufficiently large box
contains at least a positive constant times the square of its scale in distinct tuples. -/
theorem claim_B_quadratic (a : ℕ ≃ ℤ) (C : ℝ) (hC : 0 < C) (hC' : C < 2/3)
    (hg : ∃ N : ℕ, ∀ n ≥ N, ((|a n| : ℤ) : ℝ) ≤ C * (n : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ T : Finset (ℤ × ℤ × ℤ × ℤ),
      c * (m : ℝ)^2 ≤ (T.card : ℝ) ∧ ∀ v ∈ T, InBox a m v := by
  obtain ⟨N, hgrowth⟩ := hg
  obtain ⟨m₀, hm₀, hlate⟩ := exits_late a N
  let δ : ℝ := 2/C - 3
  have hδ : 0 < δ := sub_pos.mpr ((lt_div_iff₀ hC).mpr (by linarith only [hC']))
  refine ⟨δ^2 / 2, by positivity, m₀, ?_⟩
  intro m hm
  let s := ⌊δ * m⌋₊
  have hx : 0 ≤ δ * m := mul_nonneg hδ.le (Nat.cast_nonneg _)
  have hL (t : ℕ) (ht : m ≤ t) (_ : t ≤ 6*m) : 3*t + s ≤ 2 * L a t := by
    have hg := hgrowth (L a t) (hlate t (hm.trans ht))
    rw [Int.abs_eq_natAbs, Int.cast_natCast] at hg
    have htL : (t : ℝ) / C ≤ (L a t : ℝ) := by
      rw [div_le_iff₀ hC, mul_comm]
      exact (Nat.cast_le.mpr (exit_bound a t)).trans hg
    have hs : (s : ℝ) ≤ δ * t :=
      (Nat.floor_le hx).trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht) hδ.le)
    have hreal : 3*(t : ℝ) + s ≤ 2*(L a t : ℝ) := by
      calc
        _ ≤ 3*(t : ℝ) + δ * t := add_le_add_right hs _
        _ = 2*((t : ℝ) / C) := by unfold δ; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left htL (by positivity)
    exact_mod_cast hreal
  obtain ⟨T, hT, hbox⟩ := claim_B a m s (hm₀.trans hm) hL
  refine ⟨T, ?_, hbox⟩
  rw [div_mul_eq_mul_div, ← mul_pow]
  exact floor_count _ hx s T.card rfl hT

end Erdos195
