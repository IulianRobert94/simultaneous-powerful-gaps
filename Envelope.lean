/-
  Iulian Robert Andrei · Independent researcher, Bucharest, Romania.
  OpenAI Codex assisted with the mathematics, proof and implementation.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open Finset UniqueFactorizationMonoid

namespace Simultaneous

/-!
These inequalities are premises. Their analytic derivation uses the external
independent-orders comparison and the local estimates in the companion note.
The arithmetic verification in check.py is separate from Lean.
-/

/-- Variables are logarithms to base two.  The 46-normalized weight is h. -/
structure Comparisons (z k a h : ℝ) : Prop where
  A80  : 80  ≤ z-k → z < 84.65 + a*h
  A141 : 141 ≤ z-k → z < 81 + a*h
  A252 : 252 ≤ z-k → z < 80.6 + a*h
  B81  : 81  ≤ z-k → z < 81 + 32.12*h
  B84  : 84  ≤ z-k → z < 80.70 + 32.12*h
  B87  : 87  ≤ z-k → z < 80.35 + 32.12*h
  B94  : 94  ≤ z-k → z < 79.85 + 32.12*h
  B102 : 102 ≤ z-k → z < 79.20 + 32.12*h
  B109 : 109 ≤ z-k → z < 78.75 + 32.12*h
  B115 : 115 ≤ z-k → z < 78.46 + 32.12*h
  B133 : 133 ≤ z-k → z < 77.98 + 32.12*h
  B137 : 137 ≤ z-k → z < 77.95 + 32.12*h

theorem nonunit_log {z k a h r : ℝ}
    (ha : 31.7 ≤ a) (hr : 1 ≤ r) (hh : h ≤ r)
    (orCase : 46*(r-h) ≥ 6 ∨ k ≤ 3*r) (P : Comparisons z k a h) :
    z < 80.6 + max k (a*r) := by
  by_contra! hz
  have hk := (add_le_add_right (le_max_left k (a*r)) 80.6).trans hz
  have ht := (add_le_add_right (le_max_right k (a*r)) 80.6).trans hz
  have h₁ := mul_le_mul_of_nonneg_right ha (by linarith : 0 ≤ r)
  have h₂ := mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ a)
  rcases orCase with h₃|h₃
  · have h₄ := mul_le_mul_of_nonneg_left h₃ (by linarith : 0 ≤ a)
    linarith [P.A80 (by linarith)]
  · rcases le_total r 2 with he|he
    · linarith [P.B109 (by linarith)]
    rcases le_total r 6 with hf|hf
    · linarith [P.B137 (by linarith)]
    · linarith [P.A252 (by linarith)]

theorem weighted_log {z k a h : ℝ}
    (ha : 31.7 ≤ a) (hh : h = 0 ∨ 16 ≤ 46*h) (hk : k ≤ 23*h)
    (P : Comparisons z k a h) : z < 81 + a*h := by
  by_contra! hz
  rcases hh with hh|hh
  · subst h
    linarith [P.B81 (by linarith)]
  have he := mul_le_mul_of_nonneg_right ha (by linarith : 0 ≤ h)
  rcases le_total h 0.7 with h₁|h₁
  · linarith [P.B84 (by linarith)]
  rcases le_total h 1.5 with h₂|h₂
  · linarith [P.B87 (by linarith)]
  rcases le_total h 2.5 with h₃|h₃
  · linarith [P.B94 (by linarith)]
  rcases le_total h 4 with h₄|h₄
  · linarith [P.B102 (by linarith)]
  rcases le_total h 6 with h₅|h₅
  · linarith [P.B115 (by linarith)]
  rcases le_total h 7 with h₆|h₆
  · linarith [P.B133 (by linarith)]
  · linarith [P.A141 (by linarith)]

#print axioms nonunit_log
#print axioms weighted_log

end Simultaneous
