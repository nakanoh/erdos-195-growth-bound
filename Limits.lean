module

public import Mathlib.Data.EReal.Inv
public import Mathlib.Order.LiminfLimsup

@[expose] public section

namespace Erdos195

private theorem limsup_of_rational_growth (a : ℕ ≃ ℤ) (p q : ℕ) (hq : 0 < q)
    (h : ∀ N : ℕ, ∃ n ≥ N, (q : ℤ) * |a n| > (p : ℤ) * (n : ℤ)) :
    (p : EReal) / q ≤
      Filter.limsup (fun n : ℕ => (((|a n| : ℤ) : ℝ) : EReal) / (n : EReal)) Filter.atTop := by
  refine Filter.le_limsup_of_frequently_le ?_
  apply Filter.frequently_atTop.mpr
  intro N
  obtain ⟨n, hn, hratio⟩ := h (N + 1)
  refine ⟨n, (Nat.le_succ N).trans hn, ?_⟩
  change (((p : ℝ) / q : ℝ) : EReal) ≤ (((|a n| : ℤ) : ℝ) / n : ℝ)
  apply EReal.coe_le_coe
  have hn' : 0 < n := (Nat.succ_pos N).trans_le hn
  apply (div_le_div_iff₀ (Nat.cast_pos.mpr hq) (Nat.cast_pos.mpr hn')).mpr
  rw [mul_comm _ (q : ℝ)]
  exact_mod_cast hratio.le

theorem limsup_of_growth (a : ℕ ≃ ℤ)
    (h : ∀ N : ℕ, ∃ n ≥ N, 37 * |a n| > 25 * (n : ℤ)) :
    (25 : EReal) / 37 ≤
      Filter.limsup (fun n : ℕ => (((|a n| : ℤ) : ℝ) : EReal) / (n : EReal)) Filter.atTop :=
  limsup_of_rational_growth a 25 37 (by decide) h

theorem limsup_two_thirds_of_growth (a : ℕ ≃ ℤ)
    (h : ∀ N : ℕ, ∃ n ≥ N, 3 * |a n| > 2 * (n : ℤ)) :
    (2 : EReal) / 3 ≤
      Filter.limsup (fun n : ℕ => (((|a n| : ℤ) : ℝ) : EReal) / (n : EReal)) Filter.atTop :=
  limsup_of_rational_growth a 2 3 (by decide) h

end Erdos195
