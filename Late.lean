module

public import Definitions

@[expose] public section

/-!
The case where no magnitude in the window has both signs before its early threshold.
A folded interval counts both types of missing values at once.
-/

namespace Erdos195

open Finset

private def foldOuter (t : ℕ) (w : ℤ) : ℤ :=
  if 2 * w ≤ -(t : ℤ) then -w else w

private noncomputable def foldMissing (a : ℕ ≃ ℤ) (t : ℕ) : Finset ℤ :=
  Ico (-((t : ℤ) / 2)) t \ (P a t).image (foldOuter t)

/-- Only the negative half of the outer band changes sign. A collision
would put both signs into the prefix of length L(2b). -/
private theorem fold_injective {a : ℕ ≃ ℤ} {t M : ℕ}
    (hlo : 1000 * M ≤ t) (hhi : t ≤ 2600 * M)
    (hne : ∀ b : ℕ, 500 * M ≤ b → b ≤ 2600 * M → ¬ Early a b) :
    Set.InjOn (foldOuter t) (P a t) := by
  have noPair (u v : ℤ) (hu : u ∈ P a t) (hv : v ∈ P a t)
      (hl : 2 * u ≤ -(t : ℤ)) (he : -u = v) : False := by
    have := bound_P hv
    have hm : P a t ⊆ P a (2 * v.toNat) := P_mono (by omega)
    apply hne v.toNat (by omega) (by omega)
    exact ⟨hm (by rwa [show (v.toNat : ℤ) = v by omega]),
      hm (by rwa [show -(v.toNat : ℤ) = u by omega])⟩
  intro u hu v hv he
  unfold foldOuter at he
  split at he <;> split at he
  · omega
  · exact (noPair u v hu hv (by assumption) he).elim
  · exact (noPair v u hv hu (by assumption) he.symm).elim
  · exact he

private theorem foldMissing_bound {a : ℕ ≃ ℤ} {M : ℕ}
    (hL : ∀ t : ℕ, 500 * M ≤ t → t ≤ 30000 * M → 37 * t ≤ 25 * L a t)
    (hne : ∀ b : ℕ, 500 * M ≤ b → b ≤ 2600 * M → ¬ Early a b)
    (t : ℕ) (hlo : 1000 * M ≤ t) (hhi : t ≤ 2600 * M) :
    50 * (foldMissing a t).card ≤ t := by
  have sub : (P a t).image (foldOuter t) ⊆ Ico (-((t : ℤ) / 2)) t := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hx
    have := bound_P hw
    rw [mem_Ico]
    unfold foldOuter
    split <;> omega
  rw [foldMissing, card_sdiff_of_subset sub, Int.card_Ico,
    card_image_of_injOn (fold_injective hlo hhi hne), card_P]
  have := hL t (by omega) (by omega)
  omega

private theorem in_image {a : ℕ ≃ ℤ} {t : ℕ} {w : ℤ}
    (hw : -((t : ℤ) / 2) ≤ w) (hw' : w < t) (hm : w ∉ foldMissing a t) :
    ∃ v ∈ P a t, foldOuter t v = w := by
  apply mem_image.mp
  by_contra h
  exact hm (mem_sdiff.mpr ⟨mem_Ico.mpr ⟨hw, hw'⟩, h⟩)

private def signedVal (s : Bool) (w : ℤ) : ℤ := if s then -w else w

/-- A missing signed value in the central interval prevents at most one
new candidate from following a previously selected term. -/
private noncomputable def blocked (a : ℕ ≃ ℤ) (t p : ℕ) (s : Bool) : Finset ℕ :=
  (foldMissing a t).image fun w => (2 * (p : ℤ) - signedVal s w).toNat

private theorem blocked_card (a : ℕ ≃ ℤ) (t p : ℕ) (s : Bool) :
    (blocked a t p s).card ≤ (foldMissing a t).card := card_image_le

private theorem previous_mem {a : ℕ ≃ ℤ} {t p q : ℕ} {s : Bool}
    (hlo : 4 * (p : ℤ) - 2 * q > -(t : ℤ))
    (hhi : 4 * (p : ℤ) - 2 * q < (t : ℤ))
    (h : q ∉ blocked a t p s) :
    signedVal s (2 * (p : ℤ) - q) ∈ P a t := by
  let w := signedVal s (2 * (p : ℤ) - q)
  have hc : -(t : ℤ) < 2 * w ∧ 2 * w < (t : ℤ) := by
    unfold w signedVal
    split <;> omega
  have hm : w ∉ foldMissing a t := by
    intro hm
    apply h
    refine mem_image.mpr ⟨w, hm, ?_⟩
    cases s <;> simp only [w, signedVal, Bool.false_eq_true, ↓reduceIte] <;> omega
  obtain ⟨v, hv, he⟩ := in_image (by omega) (by omega) hm
  unfold foldOuter at he
  have : v = w := by split at he <;> omega
  change w ∈ P a t
  rwa [← this]

/-- Select an absolute value that occurs in the prefix and avoids two
additional sets of exclusions. -/
private theorem choose_abs (a : ℕ ≃ ℤ) (lo t : ℕ) (A B : Finset ℕ)
    (hs : (foldMissing a t).card + A.card + B.card < t - lo) :
    ∃ (r : ℕ) (s : Bool), lo ≤ r ∧ r < t ∧ signedVal s r ∈ P a t ∧ r ∉ A ∧ r ∉ B := by
  let D := (foldMissing a t).image Int.toNat
  have hD : (D ∪ A ∪ B).card < (Ico lo t).card := by
    rw [Nat.card_Ico]
    have h₁ : D.card ≤ (foldMissing a t).card := card_image_le
    have h₂ := card_union_le D A
    have h₃ := card_union_le (D ∪ A) B
    omega
  obtain ⟨r, hr, ho⟩ := exists_mem_notMem_of_card_lt_card hD
  obtain ⟨hl, ht⟩ := mem_Ico.mp hr
  simp only [mem_union, not_or] at ho
  have hm : (r : ℤ) ∉ foldMissing a t := fun h =>
    ho.1.1 (mem_image.mpr ⟨r, h, by omega⟩)
  obtain ⟨v, hv, he⟩ := in_image (by omega) (by omega) hm
  unfold foldOuter at he
  split at he
  · refine ⟨r, true, hl, ht, ?_, ho.1.2, ho.2⟩
    change -(r : ℤ) ∈ P a t
    rwa [show -(r : ℤ) = v by omega]
  · exact ⟨r, false, hl, ht, by rw [← he]; exact hv, ho.1.2, ho.2⟩

/-- For the two matching signs, three successive thresholds put the
four terms in the required order. -/
private theorem matching_pair {a : ℕ ≃ ℤ} {M p q t u v : ℕ} {s : Bool}
    (hprev : signedVal s (2 * (p : ℤ) - q) ∈ P a t)
    (hp : signedVal s p ∈ P a u) (hq : signedVal s q ∈ P a v)
    (ht : t ≤ p) (hu : u ≤ q) (hv : v + p ≤ 2 * q)
    (hgap : p + 500 * M ≤ q) (hmax : 2 * q < 50000 * M) :
    Hit a (500 * M) (50000 * M) := by
  refine ⟨signedVal s (2 * (p : ℤ) - q), signedVal s p, signedVal s q,
    signedVal s (2 * (q : ℤ) - p), prior hprev ?_, prior hp ?_, prior hq ?_, ?_⟩
  all_goals cases s <;> simp only [signedVal, Bool.false_eq_true, ↓reduceIte] <;> omega

private theorem second_choice {a : ℕ ≃ ℤ} {M x : ℕ} (s : Bool)
    (hM : 1 ≤ M) (hlo : 1000 * M ≤ x) (hhi : x < 1025 * M)
    (cap : ∀ t : ℕ, 1000 * M ≤ t → t ≤ 2600 * M → 50 * (foldMissing a t).card ≤ t) :
    ∃ (y : ℕ) (sy : Bool), 3 * x < 2 * y ∧ 25 * y < 39 * x ∧
      signedVal sy y ∈ P a ((39 * x + 24) / 25) ∧
      signedVal s (2 * (x : ℤ) - y) ∈ P a x := by
  let U := (39 * x + 24) / 25
  have cx := cap x hlo (by omega)
  have cu := cap U (by omega) (by omega)
  have hx := blocked_card a x x s
  obtain ⟨y, sy, hy₁, hy₂, hy, good, _⟩ :=
    choose_abs a (3 * x / 2 + 1) U (blocked a x x s) ∅ (by rw [card_empty]; omega)
  exact ⟨y, sy, by omega, by omega, hy, previous_mem (by omega) (by omega) good⟩

private theorem third_choice {a : ℕ ≃ ℤ} {M x y : ℕ} (s sy : Bool)
    (hM : 1 ≤ M) (hlo : 1000 * M ≤ x) (hhi : x < 1025 * M)
    (hy₁ : 3 * x < 2 * y) (hy₂ : 25 * y < 39 * x)
    (cap : ∀ t : ℕ, 1000 * M ≤ t → t ≤ 2600 * M → 50 * (foldMissing a t).card ≤ t) :
    ∃ (z : ℕ) (sz : Bool), 237 * x < 100 * z ∧ 2 * z < 5 * x ∧
      signedVal sz z ∈ P a ((5 * x + 1) / 2) ∧
      signedVal s (2 * (x : ℤ) - z) ∈ P a x ∧
      signedVal sy (2 * (y : ℤ) - z) ∈ P a ((3 * x + 1) / 2) := by
  let V := (5 * x + 1) / 2
  let B := (3 * x + 1) / 2
  have cx := cap x hlo (by omega)
  have cv := cap V (by omega) (by omega)
  have cb := cap B (by omega) (by omega)
  have hx := blocked_card a x x s
  have hy := blocked_card a B y sy
  obtain ⟨z, sz, hz₁, hz₂, hz, goodx, goody⟩ :=
    choose_abs a (237 * x / 100 + 1) V (blocked a x x s) (blocked a B y sy) (by omega)
  exact ⟨z, sz, by omega, by omega, hz, previous_mem (by omega) (by omega) goodx,
    previous_mem (by omega) (by omega) goody⟩

/-- If no pair occurs early, three prefix choices force two matching
signs. Each such match yields an ordered arithmetic progression. -/
theorem lateBranch (a : ℕ ≃ ℤ) (M : ℕ) (hM : 1 ≤ M)
    (hL : ∀ t : ℕ, 500 * M ≤ t → t ≤ 30000 * M → 37 * t ≤ 25 * L a t)
    (hne : ∀ b : ℕ, 500 * M ≤ b → b ≤ 2600 * M → ¬ Early a b) :
    Hit a (500 * M) (50000 * M) := by
  have cap := foldMissing_bound hL hne
  have c₀ := cap (1025 * M) (by omega) (by omega)
  obtain ⟨x, sx, hx₁, hx₂, hx, _, _⟩ :=
    choose_abs a (1000 * M) (1025 * M) ∅ ∅ (by rw [card_empty]; omega)
  obtain ⟨y, sy, hy₁, hy₂, hy, hxy⟩ := second_choice sx hM hx₁ hx₂ cap
  obtain ⟨z, sz, hz₁, hz₂, hz, hxz, hyz⟩ := third_choice sx sy hM hx₁ hx₂ hy₁ hy₂ cap
  by_cases h : sx = sy
  · subst sy
    exact matching_pair hxy hx hy (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases h' : sx = sz
  · subst sz
    exact matching_pair hxz hx hz (by omega) (by omega) (by omega) (by omega) (by omega)
  have h'' : sy = sz := by cases sx <;> cases sy <;> cases sz <;> trivial
  subst sz
  exact matching_pair hyz hy hz (by omega) (by omega) (by omega) (by omega) (by omega)

end Erdos195
