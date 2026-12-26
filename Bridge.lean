module

public import Definitions

@[expose] public section

namespace Erdos195

/-- The four indices of a hit witness the list formulation and retain the step bound. -/
theorem hit_witness {a : ℕ ≃ ℤ} {m R : ℕ} (h : Hit a m R) :
    ∃ (l : List ℕ) (x d : ℤ), l.Pairwise (· < ·) ∧ (l.map a).IsAPOfLengthWith 4 x d ∧
      m ≤ d.natAbs := by
  obtain ⟨x, y, z, w, hxy, hyz, hzw, h₁, h₂, hd, _⟩ := h
  refine ⟨[a.symm x, a.symm y, a.symm z, a.symm w], x, y - x, ?_, Or.inl ?_, hd⟩
  · simp [hxy, hyz, hzw, hxy.trans hyz, hyz.trans hzw, (hxy.trans hyz).trans hzw]
  · simp [show List.range 4 = [0, 1, 2, 3] from rfl]
    omega

theorem hit_hasMonotoneAP {a : ℕ ≃ ℤ} {m R : ℕ} (h : Hit a m R) : HasMonotoneAP a 4 := by
  obtain ⟨l, x, d, hlt, hap, _⟩ := hit_witness h
  exact ⟨l, ⟨x, d, hap⟩, hlt⟩

/-- Sufficiently large thresholds cannot be reached in the first N positions. -/
theorem exits_late (a : ℕ ≃ ℤ) (N : ℕ) : ∃ m : ℕ, 1 ≤ m ∧ ∀ t : ℕ, m ≤ t → N ≤ L a t := by
  induction N with
  | zero => exact ⟨1, le_rfl, fun _ _ => Nat.zero_le _⟩
  | succ N ih =>
    obtain ⟨m, hm, h⟩ := ih
    refine ⟨max m ((a N).natAbs + 1), hm.trans (le_max_left _ _), ?_⟩
    intro t ht
    obtain ⟨hmt, hNt⟩ := max_le_iff.mp ht
    refine Nat.succ_le_of_lt (lt_of_le_of_ne (h t hmt) ?_)
    intro heq
    have hexit := exit_bound a t
    rw [← heq] at hexit
    exact Nat.not_lt_of_ge hexit hNt

end Erdos195
