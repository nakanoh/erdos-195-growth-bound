/-
Copyright 2025 The Formal Conjectures Authors.
The three list and progression definitions below are reproduced unchanged.
This file adds the definitions and prefix lemmas for the present results.
Licensed under the Apache License, Version 2.0. See LICENSE.
-/
module

public import Mathlib.Algebra.Module.NatInt
public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Ring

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

theorem exit_exists (a : ℕ ≃ ℤ) (t : ℕ) : ∃ n, t ≤ (a n).natAbs := by
  refine ⟨a.symm (t : ℤ), ?_⟩
  rw [a.apply_symm_apply, Int.natAbs_natCast]

/-- First index of an entry of absolute value at least t. -/
noncomputable def L (a : ℕ ≃ ℤ) (t : ℕ) : ℕ := Nat.find (exit_exists a t)

/-- Values strictly before the first exit. -/
noncomputable def P (a : ℕ ≃ ℤ) (t : ℕ) : Finset ℤ :=
  (Finset.range (L a t)).image a

/-- Both signs of b occur before the first exit at threshold 2b. -/
def Early (a : ℕ ≃ ℤ) (b : ℕ) : Prop := (b : ℤ) ∈ P a (2*b) ∧ -(b : ℤ) ∈ P a (2*b)

/-- Central missing values, including both endpoints of the closed interval. -/
noncomputable def holes (a : ℕ ≃ ℤ) (b : ℕ) : Finset ℤ :=
  Finset.Icc (-(2*(b : ℤ))) (2*(b : ℤ)) \ P a (3*b)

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

theorem exit_bound (a : ℕ ≃ ℤ) (t : ℕ) : t ≤ (a (L a t)).natAbs :=
  Nat.find_spec (exit_exists a t)

theorem mem_P {a : ℕ ≃ ℤ} {t : ℕ} {x : ℤ} : x ∈ P a t ↔ a.symm x < L a t := by
  simp only [P, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨n, hn, rfl⟩
    simpa using hn
  · exact fun h => ⟨a.symm x, h, a.apply_symm_apply x⟩

theorem card_P (a : ℕ ≃ ℤ) (t : ℕ) : (P a t).card = L a t := by
  rw [P, Finset.card_image_of_injective _ a.injective, Finset.card_range]

theorem bound_P {a : ℕ ≃ ℤ} {t : ℕ} {x : ℤ} (hx : x ∈ P a t) : x.natAbs < t := by
  have h := Nat.find_min (exit_exists a t) (mem_P.mp hx)
  rw [a.apply_symm_apply] at h
  exact lt_of_not_ge h

theorem L_mono {a : ℕ ≃ ℤ} {s t : ℕ} (hst : s ≤ t) : L a s ≤ L a t :=
  Nat.find_min' (exit_exists a s) (hst.trans (exit_bound a t))

theorem P_mono {a : ℕ ≃ ℤ} {s t : ℕ} (hst : s ≤ t) : P a s ⊆ P a t :=
  fun _ hx => mem_P.mpr ((mem_P.mp hx).trans_le (L_mono hst))

theorem prior {a : ℕ ≃ ℤ} {t : ℕ} {x y : ℤ} (hx : x ∈ P a t) (hy : t ≤ y.natAbs) :
    a.symm x < a.symm y := by
  have h : y ∉ P a t := fun h => Nat.not_lt_of_ge hy (bound_P h)
  exact (mem_P.mp hx).trans_le (le_of_not_gt (mt mem_P.mpr h))

end Erdos195
