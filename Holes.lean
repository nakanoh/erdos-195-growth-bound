module

public import Seed

/-! Bounds on the missing values forced by an early pair. -/

@[expose] public section

open Finset

namespace Erdos195

private theorem third_mem_missing {a : ℕ ≃ ℤ} {b m R : ℕ} {w : ℤ}
    (hm : m ≤ b) (hR : 5 * b ≤ R) (he : Early a b) (hn : ¬ Hit a m R)
    (hw : w ∈ P a b) : third b w ∈ missing a (3 * b) := by
  refine mem_sdiff.mpr ⟨mem_Ioo.mpr ?_, fun hx => hn (seed_hit hm hR he hw hx)⟩
  have hw' := bound_P hw
  have hx := third_abs b w
  omega

/-- Each value in the first prefix forces its own missing third term. -/
theorem pair_bound (a : ℕ ≃ ℤ) (b m R : ℕ) (hb : 1 ≤ b) (hm : m ≤ b)
    (hR : 5 * b ≤ R) (he : Early a b) (hn : ¬ Hit a m R) :
    L a b + L a (3 * b) ≤ 6 * b - 1 := by
  have hsub : (P a b).image (third b) ⊆ missing a (3 * b) := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
    exact third_mem_missing hm hR he hn hw
  have hcard := card_le_card hsub
  rw [card_image_of_injective _ (third_inj b), card_P] at hcard
  have htotal := card_missing a (3 * b)
  omega

/-- Only the seed zero can map to the central interval. Removing that seed
allows us to count central holes separately from all remaining third terms. -/
theorem holes_bound (a : ℕ ≃ ℤ) (b m R : ℕ) (hb : 1 ≤ b) (hm : m ≤ b)
    (hR : 5 * b ≤ R) (he : Early a b) (hn : ¬ Hit a m R) :
    (holes a b).card + L a b + L a (3 * b) ≤ 6 * b := by
  let S := ((P a b).erase 0).image (third b)
  have hdis : Disjoint (holes a b) S := by
    apply disjoint_left.mpr
    intro x hx hs
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hs
    have hne := (mem_erase.mp hw).1
    have hinner := mem_Icc.mp (mem_sdiff.mp hx).1
    have hout := third_abs b w
    omega
  have hsub : holes a b ∪ S ⊆ missing a (3 * b) := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · obtain ⟨hi, hn'⟩ := mem_sdiff.mp h
      rw [mem_Icc] at hi
      exact mem_sdiff.mpr ⟨mem_Ioo.mpr (by omega), hn'⟩
    · obtain ⟨w, hw, rfl⟩ := mem_image.mp h
      exact third_mem_missing hm hR he hn (mem_erase.mp hw).2
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint hdis] at hcard
  have hs : S.card = ((P a b).erase 0).card := card_image_of_injective _ (third_inj b)
  have hrem := pred_card_le_card_erase (s := P a b) (a := 0)
  rw [card_P] at hrem
  have htotal := card_missing a (3 * b)
  omega

end Erdos195
