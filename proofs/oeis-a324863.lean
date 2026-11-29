import OMAStatements.S_oeis_a324863

open OMA.S_oeis_a324863

/-- At 2 * 7^6 the two largest transformed bit lengths are both 11.
The original bit mask is 1009, of length 10. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a324863.main) := by
  intro h
  have e := h 235298 (by decide)
  have leftValue : bitLength (mask 235298) = 10 := by decide +kernel
  have rightValue :
      ((divisorList 235298).map fun d => bitLength (transform d)).foldl max 0 = 11 := by
    decide +kernel
  exact (by decide : (10 : Nat) ≠ 11) (leftValue.symm.trans (e.trans rightValue))
