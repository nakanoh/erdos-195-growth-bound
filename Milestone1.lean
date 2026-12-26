module

public import Bridge
public import Seed
public import Limits
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Claim B. Count pairs (b,w), then embed those pairs into ordered tuples of
four integer values. No bound on the positions of the four values is required. -/

@[expose] public section

namespace Erdos195
open Finset

/-- The magnitudes in the outer half for which both signs have occurred. -/
private noncomputable def pairs (a : ℕ ≃ ℤ) (m : ℕ) : Finset ℕ :=
  (Ico m (2*m)).filter (fun b => (b : ℤ) ∈ P a (2*m) ∧ -(b : ℤ) ∈ P a (2*m))

/-- Every failed pair consumes a different missing value. -/
private theorem many_pairs (a : ℕ ≃ ℤ) (m s : ℕ) (hm : 1 ≤ m)
    (h : 3*(2*m) + s ≤ 2 * L a (2*m)) :
    1 + (s+1)/2 ≤ (pairs a m).card := by
  let f (b : ℕ) : ℤ := if (b : ℤ) ∈ P a (2*m) then -(b : ℤ) else (b : ℤ)
  have hf (b : ℕ) : (f b).natAbs = b := by
    unfold f
    split <;> omega
  have hcount : (Ico m (2*m) \ pairs a m).card ≤ (missing a (2*m)).card := by
    apply card_le_card_of_injOn f
    · intro b hb
      obtain ⟨hi, hbad⟩ := mem_sdiff.mp hb
      refine mem_sdiff.mpr ⟨mem_Ioo.mpr ?_, ?_⟩
      · have := hf b
        rw [mem_Ico] at hi
        omega
      · unfold f
        split
        · exact fun hn => hbad (mem_filter.mpr ⟨hi, by assumption, hn⟩)
        · assumption
    · intro x _ y _ he
      exact (hf x).symm.trans ((congrArg Int.natAbs he).trans (hf y))
  have hsum := card_sdiff_add_card_eq_card
    (show pairs a m ⊆ Ico m (2*m) from filter_subset _ _)
  rw [Nat.card_Ico] at hsum
  have ht := card_missing a (2*m)
  omega

/-- First terms whose corresponding third term has already appeared by L(3b). -/
private noncomputable def good (a : ℕ ≃ ℤ) (b : ℕ) : Finset ℤ :=
  (P a b).filter (fun w => third b w ∈ P a (3*b))

private theorem many_good (a : ℕ ≃ ℤ) (b s : ℕ) (hb : 1 ≤ b)
    (h₁ : 3*b + s ≤ 2 * L a b) (h₃ : 3*(3*b) + s ≤ 2 * L a (3*b)) :
    s + 1 ≤ (good a b).card := by
  have hcount : (P a b \ good a b).card ≤ (missing a (3*b)).card := by
    apply card_le_card_of_injOn (third b) _ (third_inj b).injOn
    intro w hw
    obtain ⟨hw, hbad⟩ := mem_sdiff.mp hw
    refine mem_sdiff.mpr ⟨mem_Ioo.mpr ?_, fun hx => hbad (mem_filter.mpr ⟨hw, hx⟩)⟩
    have := bound_P hw
    have := third_abs b w
    omega
  have hsum := card_sdiff_add_card_eq_card
    (show good a b ⊆ P a b from filter_subset _ _)
  rw [card_P] at hsum
  have ht := card_missing a (3*b)
  omega

private def tuple (q : Σ _ : ℕ, ℤ) : ℤ × ℤ × ℤ × ℤ :=
  (q.2, pivot q.1 q.2, third q.1 q.2, fourth q.1 q.2)

private theorem tuple_inj : Function.Injective tuple := by
  have hl : Function.LeftInverse
      (fun v : ℤ × ℤ × ℤ × ℤ => (⟨v.2.1.natAbs, v.1⟩ : Σ _ : ℕ, ℤ)) tuple := by
    rintro ⟨b,w⟩
    simp [tuple, pivot_abs]
  exact hl.injective

private theorem tuple_mem {a : ℕ ≃ ℤ} {m b : ℕ} {w : ℤ}
    (hb : b ∈ pairs a m) (hw : w ∈ good a b) : InBox a m (tuple ⟨b,w⟩) := by
  obtain ⟨hi, hp, hn⟩ := mem_filter.mp hb
  rw [mem_Ico] at hi
  have sub : P a (2*m) ⊆ P a (2*b) := P_mono (by omega)
  have he : Early a b := ⟨sub hp, sub hn⟩
  obtain ⟨hw, hx⟩ := mem_filter.mp hw
  obtain ⟨h₁, h₂, h₃⟩ := seed_order he hw hx
  have := bound_P hw
  dsimp only [tuple, InBox]
  refine ⟨h₁, h₂, h₃, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold third
    omega
  · unfold third fourth
    omega
  · rw [step_abs]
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

/-- Claim B, including the lower count (1 + ceil(s/2)) * (s+1). -/
theorem claim_B (a : ℕ ≃ ℤ) (m s : ℕ) (hm : 1 ≤ m)
    (hL : ∀ t : ℕ, m ≤ t → t ≤ 6*m → 3*t + s ≤ 2 * L a t) :
    ∃ T : Finset (ℤ × ℤ × ℤ × ℤ),
      (1 + (s+1)/2) * (s+1) ≤ T.card ∧ ∀ v ∈ T, InBox a m v := by
  refine ⟨((pairs a m).sigma (good a)).image tuple, ?_, ?_⟩
  · rw [card_image_of_injective _ tuple_inj, card_sigma]
    calc
      _ ≤ (pairs a m).card * (s+1) :=
        Nat.mul_le_mul_right _ (many_pairs a m s hm (hL (2*m) (by omega) (by omega)))
      _ = ∑ _b ∈ pairs a m, (s+1) := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := by
        apply sum_le_sum
        intro b hb
        have hi := mem_Ico.mp (mem_filter.mp hb).1
        exact many_good a b s (by omega)
          (hL b hi.1 (by omega)) (hL (3*b) (by omega) (by omega))
  · intro v hv
    obtain ⟨⟨b,w⟩, hbw, rfl⟩ := mem_image.mp hv
    exact tuple_mem (mem_sigma.mp hbw).1 (mem_sigma.mp hbw).2

/-- The threshold case s = 0 already forces a four-term progression. -/
theorem two_thirds_finite (a : ℕ ≃ ℤ) (m : ℕ) (hm : 1 ≤ m)
    (hL : ∀ t : ℕ, m ≤ t → t ≤ 6*m → 3*t ≤ 2 * L a t) : Hit a m (10*m) := by
  obtain ⟨T, hT, hv⟩ := claim_B a m 0 hm hL
  obtain ⟨⟨x,y,z,w⟩, h⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,_,hx,hy,hz,hw⟩ := hv _ h
  exact ⟨x,y,z,w,h₁,h₂,h₃,h₄,h₅,h₆,hx,hy,hz,hw⟩

theorem two_thirds (a : ℕ ≃ ℤ) (hno : ¬ HasMonotoneAP a 4) :
    ∀ N : ℕ, ∃ n ≥ N, 3 * |a n| > 2 * (n : ℤ) := by
  intro N
  obtain ⟨m, hm, h⟩ := exits_late a N
  by_contra! hbad
  apply hno
  apply hit_hasMonotoneAP (two_thirds_finite a m hm ?_)
  intro t ht _
  have hexit := exit_bound a t
  have hslow := hbad (L a t) (h t ht)
  rw [Int.abs_eq_natAbs] at hslow
  omega

theorem two_thirds_limsup (a : ℕ ≃ ℤ) (hno : ¬ HasMonotoneAP a 4) :
    (2 : EReal) / 3 ≤
      Filter.limsup (fun n : ℕ => (((|a n| : ℤ) : ℝ) : EReal) / (n : EReal)) Filter.atTop :=
  limsup_two_thirds_of_growth a (two_thirds a hno)

end Erdos195
