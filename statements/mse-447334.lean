import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Lower approximation by a coprime pair

Source: https://math.stackexchange.com/questions/447334
Posed by Oleg Verbitsky and discussed by Alex Ravsky. Credit: @darad124.

For positive n, radius n is the least d that works simultaneously for every
second endpoint m ≥ n. The source expects this radius to be unbounded but
small compared with n, and reports a sublinear bound via prime gaps.
For the open-ended asymptotic question we propose the normal order log log n.
The exceptional endpoints have natural density zero for each fixed relative tolerance.
-/

namespace OMA.S_mse_447334

def works (n d : ℕ) : Prop :=
  ∀ m ≥ n, ∃ a b : ℕ, 0 < a ∧ a ≤ n ∧ n ≤ a+d ∧
    0 < b ∧ b ≤ m ∧ m ≤ b+d ∧ a.Coprime b

noncomputable def radius (n : ℕ) : ℕ := by
  classical
  exact if h : ∃ d, works n d then Nat.find h else 0

def qualitativeBounds : Prop :=
    (∀ k : ℕ, ∃ n : ℕ, 0 < n ∧ k < radius n) ∧
    (∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, k * radius n ≤ n)

noncomputable def exceptionalCount (X : ℕ) (ε : ℝ) : ℕ := by
  classical
  exact ((Finset.range (X+1)).filter fun n =>
    3 ≤ n ∧ ε < |(radius n : ℝ) / Real.log (Real.log n) - 1|).card

theorem main : qualitativeBounds ∧ ∀ ε : ℝ, 0 < ε →
    Filter.Tendsto (fun X : ℕ => (exceptionalCount X ε : ℝ) / X)
      Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_447334
