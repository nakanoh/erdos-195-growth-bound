module

public import Definitions

@[expose] public section

open Finset
namespace Erdos195

-- The signed first term z has third term 2u − z or −2u − z.
private def epThird (u : ℕ) (z : ℤ) : ℤ :=
  if z < 0 then 2 * (u : ℤ) - z else -2 * (u : ℤ) - z

private theorem epThird_injective (u : ℕ) : Function.Injective (epThird u) := by
  intro x y he
  unfold epThird at he
  split_ifs at he <;> omega

private theorem epAvoid (u : ℕ) (A B : Finset ℤ) (L R : ℕ)
    (hL : 0 < L) (h : A.card + B.card < 2 * (R + 1 - L)) :
    ∃ z : ℤ, L ≤ z.natAbs ∧ z.natAbs ≤ R ∧ z ∉ A ∧ epThird u z ∉ B := by
  let S := Icc (L : ℤ) R ∪ Icc (-(R : ℤ)) (-(L : ℤ))
  have hs : A.card + B.card < S.card := by
    have hd : Disjoint (Icc (L : ℤ) R) (Icc (-(R : ℤ)) (-(L : ℤ))) := by
      apply disjoint_left.mpr
      intro z hz hz'
      rw [mem_Icc] at hz hz'
      omega
    unfold S
    rw [card_union_of_disjoint hd, Int.card_Icc, Int.card_Icc]
    omega
  have hcard : B.card < ((S \ A).image (epThird u)).card := by
    rw [card_image_of_injective _ (epThird_injective u)]
    have hle := card_le_card_sdiff_add_card (s := S) (t := A)
    omega
  obtain ⟨_, hz, hz'⟩ := exists_mem_notMem_of_card_lt_card hcard
  obtain ⟨z, hza, rfl⟩ := mem_image.mp hz
  obtain ⟨hmem, hna⟩ := mem_sdiff.mp hza
  refine ⟨z, ?_, ?_, hna, hz'⟩ <;> simp only [S, mem_union, mem_Icc] at hmem <;> omega

private theorem epNatAbs (A : Finset ℤ) (lo hi : ℕ)
    (h : A.card < hi + 1 - lo) :
    ∃ n : ℕ, lo ≤ n ∧ n ≤ hi ∧ (n : ℤ) ∉ A ∧ -(n : ℤ) ∉ A := by
  have hs : (A.image Int.natAbs).card < (Icc lo hi).card := by
    rw [Nat.card_Icc]
    exact lt_of_le_of_lt card_image_le h
  obtain ⟨n, hn, hn'⟩ := exists_mem_notMem_of_card_lt_card hs
  obtain ⟨hl, hu⟩ := mem_Icc.mp hn
  refine ⟨n, hl, hu, ?_, ?_⟩
  · intro hmem
    exact hn' (mem_image.mpr ⟨(n : ℤ), hmem, by omega⟩)
  · intro hmem
    exact hn' (mem_image.mpr ⟨-(n : ℤ), hmem, by omega⟩)

private theorem epMem {a : ℕ ≃ ℤ} {b : ℕ} {x : ℤ}
    (ha : x.natAbs ≤ 2 * b) (hn : x ∉ holes a b) : x ∈ P a (3 * b) := by
  by_contra h
  exact hn (mem_sdiff.mpr ⟨mem_Icc.mpr (by omega), h⟩)

-- If there are fewer missing signed values than magnitudes in the interval,
-- at least one magnitude occurs with both signs.
private theorem epPair (a : ℕ ≃ ℤ) (b lo hi : ℕ)
    (hmax : hi ≤ 2 * b) (h : (holes a b).card < hi + 1 - lo) :
    ∃ n : ℕ, lo ≤ n ∧ n ≤ hi ∧ (n : ℤ) ∈ P a (3 * b) ∧ -(n : ℤ) ∈ P a (3 * b) := by
  obtain ⟨n, hl, hu, hp, hn⟩ := epNatAbs (holes a b) lo hi h
  exact ⟨n, hl, hu, epMem (by omega) hp, epMem (by omega) hn⟩

private theorem epEarly {a : ℕ ≃ ℤ} {b n : ℕ} (ht : 3 * b ≤ 2 * n)
    (hp : (n : ℤ) ∈ P a (3 * b)) (hn : -(n : ℤ) ∈ P a (3 * b)) : Early a n :=
  ⟨P_mono ht hp, P_mono ht hn⟩

-- For each magnitude r in the open interval (3(d-u)/2, 2(d-u)), both signs
-- are candidates. Removing the missing first and third terms still leaves one.
private theorem epTerms (a : ℕ ≃ ℤ) (b u d : ℕ)
    (h0 : 500 ≤ b) (h1 : 48 * b + 100 * u ≤ 100 * d)
    (h2 : 100 * d ≤ 82 * b + 100 * u) (h3 : 100 * d ≤ 382 * b)
    (h4 : 25 * (holes a b).card ≤ 2 * b) (h5 : 25 * (holes a d).card ≤ 2 * d) :
    ∃ z : ℤ, 3 * (d - u) < 2 * z.natAbs ∧ z.natAbs < 2 * (d - u) ∧
      z ∈ P a (3 * b) ∧ epThird u z ∈ P a (3 * d) := by
  obtain ⟨z, hl, hr, hz, hx⟩ := epAvoid u (holes a b) (holes a d)
    (3 * (d - u) / 2 + 1) (2 * (d - u) - 1) (by omega) (by omega)
  have hlo : 3 * (d - u) < 2 * z.natAbs := by omega
  have hhi : z.natAbs < 2 * (d - u) := by omega
  refine ⟨z, hlo, hhi, epMem (by omega) hz, epMem ?_ hx⟩
  unfold epThird
  split <;> omega

private theorem epHit (a : ℕ ≃ ℤ) (M b c u d : ℕ) (z : ℤ)
    (hb : 500 * M ≤ b) (hb' : b ≤ 2600 * M) (hc : c ≤ 2 * b)
    (hu : 3 * b ≤ u) (hd : 100 * d ≤ 382 * b)
    (hlo : 3 * (d - u) < 2 * z.natAbs) (hhi : z.natAbs < 2 * (d - u))
    (hz : z ∈ P a (3 * b)) (hp : (u : ℤ) ∈ P a (3 * c)) (hn : -(u : ℤ) ∈ P a (3 * c))
    (hx : epThird u z ∈ P a (3 * d)) : Hit a (500 * M) (50000 * M) := by
  by_cases h : z < 0
  · rw [epThird, ite_eq_left h] at hx
    refine ⟨z, u, 2 * (u : ℤ) - z, 3 * (u : ℤ) - 2 * z,
      prior hz ?_, prior hp ?_, prior hx ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · rw [epThird, ite_eq_right h] at hx
    refine ⟨z, -(u : ℤ), -2 * (u : ℤ) - z, -3 * (u : ℤ) - 2 * z,
      prior hz ?_, prior hn ?_, prior hx ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- The early pair case in the finite theorem. -/
theorem earlyBranch (a : ℕ ≃ ℤ) (M : ℕ) (hM : 1 ≤ M)
    (hh : ∀ b : ℕ, 500 * M ≤ b → b ≤ 10000 * M → Early a b → 25 * (holes a b).card ≤ 2 * b)
    (b : ℕ) (hb : 500 * M ≤ b) (hb' : b ≤ 2600 * M) (he : Early a b) :
    Hit a (500 * M) (50000 * M) := by
  have hhb := hh b hb (by omega) he
  obtain ⟨c, hc, hc', cp, cn⟩ := epPair a b ((191 * b + 99) / 100) (2 * b)
    (by omega) (by omega)
  have ec := epEarly (by omega : 3 * b ≤ 2 * c) cp cn
  have hhc := hh c (by omega) (by omega) ec
  obtain ⟨d, hd, hd', dp, dn⟩ := epPair a c ((365 * b + 99) / 100) (382 * b / 100)
    (by omega) (by omega)
  have ed := epEarly (by omega : 3 * c ≤ 2 * d) dp dn
  have hhd := hh d (by omega) (by omega) ed
  obtain ⟨u, hu, hu', up, un⟩ := epPair a c (3 * b) (317 * b / 100) (by omega) (by omega)
  obtain ⟨z, hlo, hhi, hz, hx⟩ := epTerms a b u d
    (by omega) (by omega) (by omega) (by omega) hhb hhd
  exact epHit a M b c u d z hb hb' hc' hu (by omega) hlo hhi hz up un hx

end Erdos195
