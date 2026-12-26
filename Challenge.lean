/-
Copyright 2025 The Formal Conjectures Authors.
The three list and progression definitions are reproduced unchanged.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
module

public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.EReal.Inv
public import Mathlib.Order.LiminfLimsup

/-!
# Growth and counts of four-term arithmetic progressions in permutations of the integers

This file states the twelve comparison targets. Only their proofs are left open.
The proofs are checked in Solution, which does not import this module.
The optimal length in Erdős problem 195 is left open.
-/

@[expose] public section

/-! Definitions for the growth and counting questions associated to Erdős 195.
The following three definitions are taken verbatim from
FormalConjecturesForMathlib/Combinatorics/AP/Basic.lean. -/
section
variable {α : Type*} [AddCommMonoid α]

/-- A list forming an arithmetic progression in either orientation. -/
def List.IsAPOfLengthWith (s : List α) (l : ℕ) (a d : α) : Prop :=
  s = (List.range l).map (fun n ↦ a + n • d) ∨ s = (List.range l).reverse.map (fun n ↦ a + n • d)

/-- An arithmetic progression of specified length with unspecified start and step. -/
def List.IsAPOfLength (s : List α) (l : ℕ) : Prop :=
  ∃ a d : α, s.IsAPOfLengthWith l a d

/-- Some strictly increasing list of indices selects a progression of length k. -/
def HasMonotoneAP {β : Type*} [Preorder β] (f : β → α) (k : ℕ) : Prop :=
  ∃ l : List β, (l.map f).IsAPOfLength k ∧ l.Pairwise (· < ·)
end

namespace Erdos195

/-- Existence witness required by Nat.find in the definition of L. -/
lemma exit_exists (a : ℕ ≃ ℤ) (t : ℕ) : ∃ n, t ≤ (a n).natAbs := by
  refine ⟨a.symm (t : ℤ), ?_⟩
  rw [a.apply_symm_apply, Int.natAbs_natCast]

/-- First index of an entry of absolute value at least t. -/
noncomputable def L (a : ℕ ≃ ℤ) (t : ℕ) : ℕ := Nat.find (exit_exists a t)

/-- A four-term progression in order of occurrence, with absolute step at least m
and absolute values strictly less than R. The positions themselves are unrestricted. -/
def Hit (a : ℕ ≃ ℤ) (m R : ℕ) : Prop :=
  ∃ x y z w : ℤ, a.symm x < a.symm y ∧ a.symm y < a.symm z ∧ a.symm z < a.symm w ∧
  y - x = z - y ∧ z - y = w - z ∧ m ≤ (y - x).natAbs ∧
  x.natAbs < R ∧ y.natAbs < R ∧ z.natAbs < R ∧ w.natAbs < R

/-- Each tuple represents four distinct values in the given order.
The box bounds the values, not their positions. -/
def InBox (a : ℕ ≃ ℤ) (m : ℕ) (v : ℤ × ℤ × ℤ × ℤ) : Prop :=
  let (x, y, z, w) := v
  a.symm x < a.symm y ∧ a.symm y < a.symm z ∧ a.symm z < a.symm w ∧
  y - x = z - y ∧ z - y = w - z ∧ m ≤ (y - x).natAbs ∧ (y - x).natAbs < 4*m ∧
  x.natAbs < 10*m ∧ y.natAbs < 10*m ∧ z.natAbs < 10*m ∧ w.natAbs < 10*m

-- Only the statement module contains intentional proof placeholders.
section
set_option warn.sorry false

/-- B. Count distinct ordered quadruples in the value box, with steps in [m, 4m) in absolute value. -/
theorem claim_B (a : ℕ ≃ ℤ) (m s : ℕ) (hm : 1 ≤ m)
    (hL : ∀ t : ℕ, m ≤ t → t ≤ 6*m → 3*t + s ≤ 2 * L a t) :
    ∃ T : Finset (ℤ × ℤ × ℤ × ℤ),
      (1 + (s+1)/2) * (s+1) ≤ T.card ∧ ∀ v ∈ T, InBox a m v := by sorry

/-- The zero-slack case of B already forces one progression. -/
theorem two_thirds_finite (a : ℕ ≃ ℤ) (m : ℕ) (hm : 1 ≤ m)
    (hL : ∀ t : ℕ, m ≤ t → t ≤ 6*m → 3*t ≤ 2 * L a t) : Hit a m (10*m) := by sorry

/-- Avoidance forces strict growth beyond the two-thirds threshold arbitrarily far out. -/
theorem two_thirds (a : ℕ ≃ ℤ) (hno : ¬ HasMonotoneAP a 4) :
    ∀ N : ℕ, ∃ n ≥ N, 3 * |a n| > 2 * (n : ℤ) := by sorry

/-- The corresponding lower bound on the extended-real upper limit. -/
theorem two_thirds_limsup (a : ℕ ≃ ℤ) (hno : ¬ HasMonotoneAP a 4) :
    (2 : EReal) / 3 ≤
      Filter.limsup (fun n : ℕ => (((|a n| : ℤ) : ℝ) : EReal) / (n : EReal)) Filter.atTop := by sorry

/-- An eventual linear bound strictly below two thirds forces a quadratic count. -/
theorem claim_B_quadratic (a : ℕ ≃ ℤ) (C : ℝ) (hC : 0 < C) (hC' : C < 2/3)
    (hg : ∃ N : ℕ, ∀ n ≥ N, ((|a n| : ℤ) : ℝ) ≤ C * (n : ℝ)) :
    ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ T : Finset (ℤ × ℤ × ℤ × ℤ),
      c * (m : ℝ)^2 ≤ (T.card : ℝ) ∧ ∀ v ∈ T, InBox a m v := by sorry

/-- C. A first-exit condition on one scale window forces a progression of large step. -/
theorem claim_C (a : ℕ ≃ ℤ) (M : ℕ) (hM : 1 ≤ M)
    (hL : ∀ t : ℕ, 500*M ≤ t → t ≤ 30000*M → 37*t ≤ 25 * L a t) :
    Hit a (500*M) (50000*M) := by sorry

/-- An avoiding order must violate the first-exit inequality in each scale window. -/
theorem claim_C_obstruction (a : ℕ ≃ ℤ) (hno : ¬ HasMonotoneAP a 4)
    (M : ℕ) (hM : 1 ≤ M) :
    ∃ t : ℕ, 500*M ≤ t ∧ t ≤ 30000*M ∧ 25 * L a t < 37*t := by sorry

/-- A. The strict integer growth inequality holds arbitrarily far out under avoidance. -/
theorem claim_A (a : ℕ ≃ ℤ) (hno : ¬ HasMonotoneAP a 4) :
    ∀ N : ℕ, ∃ n ≥ N, 37 * |a n| > 25 * (n : ℤ) := by sorry

/-- A. The extended-real upper limit is at least 25/37 under avoidance. -/
theorem claim_A_limsup (a : ℕ ≃ ℤ) (hno : ¬ HasMonotoneAP a 4) :
    (25 : EReal) / 37 ≤
      Filter.limsup (fun n : ℕ => (((|a n| : ℤ) : ℝ) : EReal) / (n : EReal)) Filter.atTop := by sorry

/-- The eventual growth bound supplies a progression at every sufficiently large scale. -/
theorem claim_A_all_scales (a : ℕ ≃ ℤ)
    (hg : ∃ N : ℕ, ∀ n ≥ N, 37 * |a n| ≤ 25 * (n : ℤ)) :
    ∃ M₀ : ℕ, ∀ M ≥ M₀, Hit a (500*M) (50000*M) := by sorry

/-- A. Under that bound, the absolute common differences are unbounded. -/
theorem claim_A_large_steps (a : ℕ ≃ ℤ)
    (hg : ∃ N : ℕ, ∀ n ≥ N, 37 * |a n| ≤ 25 * (n : ℤ)) :
    ∀ K : ℕ, ∃ (l : List ℕ) (x d : ℤ), l.Pairwise (· < ·) ∧
      (l.map a).IsAPOfLengthWith 4 x d ∧ K < d.natAbs := by sorry

/-- In particular, such growth forces the original list-based progression predicate. -/
theorem claim_A_forces (a : ℕ ≃ ℤ)
    (hg : ∃ N : ℕ, ∀ n ≥ N, 37 * |a n| ≤ 25 * (n : ℤ)) :
    HasMonotoneAP a 4 := by sorry

end

end Erdos195
