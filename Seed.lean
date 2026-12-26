module

public import Definitions

@[expose] public section

namespace Erdos195
open Finset

/-- Missing values strictly between the two thresholds. -/
noncomputable def missing (a : ℕ ≃ ℤ) (t : ℕ) : Finset ℤ :=
  Ioo (-(t : ℤ)) (t : ℤ) \ P a t

theorem card_missing (a : ℕ ≃ ℤ) (t : ℕ) :
    (missing a t).card + L a t = 2*t - 1 := by
  have hsub : P a t ⊆ Ioo (-(t : ℤ)) (t : ℤ) := by
    intro w hw
    have := bound_P hw
    rw [mem_Ioo]
    omega
  unfold missing
  rw [← card_P a t, card_sdiff_add_card_eq_card hsub, Int.card_Ioo]
  omega

/-- Choose the second term with the sign opposite to the first (positive at zero). -/
def pivot (b : ℕ) (w : ℤ) : ℤ := if w ≤ 0 then (b : ℤ) else -(b : ℤ)
def third (b : ℕ) (w : ℤ) : ℤ := 2 * pivot b w - w
def fourth (b : ℕ) (w : ℤ) : ℤ := 3 * pivot b w - 2*w

theorem pivot_abs (b : ℕ) (w : ℤ) : (pivot b w).natAbs = b := by
  unfold pivot
  split <;> omega

theorem third_abs (b : ℕ) (w : ℤ) : (third b w).natAbs = 2*b + w.natAbs := by
  unfold third pivot
  split <;> omega

theorem fourth_abs (b : ℕ) (w : ℤ) : (fourth b w).natAbs = 3*b + 2*w.natAbs := by
  unfold fourth pivot
  split <;> omega

theorem step_abs (b : ℕ) (w : ℤ) : (pivot b w - w).natAbs = b + w.natAbs := by
  unfold pivot
  split <;> omega

theorem third_inj (b : ℕ) : Function.Injective (third b) := by
  intro x y h
  unfold third pivot at h
  split_ifs at h <;> omega

theorem seed_order {a : ℕ ≃ ℤ} {b : ℕ} {w : ℤ}
    (he : Early a b) (hw : w ∈ P a b) (hx : third b w ∈ P a (3*b)) :
    a.symm w < a.symm (pivot b w) ∧
    a.symm (pivot b w) < a.symm (third b w) ∧
    a.symm (third b w) < a.symm (fourth b w) := by
  have hp : pivot b w ∈ P a (2*b) := by
    unfold pivot
    split
    · exact he.1
    · exact he.2
  exact ⟨prior hw (pivot_abs b w).symm.le,
    prior hp (by rw [third_abs]; omega), prior hx (by rw [fourth_abs]; omega)⟩

theorem seed_hit {a : ℕ ≃ ℤ} {b m R : ℕ} {w : ℤ}
    (hm : m ≤ b) (hR : 5*b ≤ R) (he : Early a b)
    (hw : w ∈ P a b) (hx : third b w ∈ P a (3*b)) : Hit a m R := by
  obtain ⟨h₁, h₂, h₃⟩ := seed_order he hw hx
  have h := bound_P hw
  refine ⟨w, pivot b w, third b w, fourth b w, h₁, h₂, h₃, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold third
    omega
  · unfold third fourth
    omega
  · rw [step_abs]
    omega
  · omega
  · rw [pivot_abs]
    omega
  · rw [third_abs]
    omega
  · rw [fourth_abs]
    omega

end Erdos195
