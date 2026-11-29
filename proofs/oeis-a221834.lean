import OMAStatements.S_oeis_a221834

open OMA.S_oeis_a221834

/-- This counterexample uses the indexing of the source's worked example. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a221834.main) := by
  intro h
  have h8 := h 8 (by decide)
  have leftCount : a 9 = 111 := by decide
  have rightCount : frozenCount 8 = 110 := by decide
  exact (by decide : (111 : Nat) ≠ 110) (leftCount.symm.trans (h8.trans rightCount))
