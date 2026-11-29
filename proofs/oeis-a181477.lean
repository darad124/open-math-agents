import OMAStatements.S_oeis_a181477

open OMA.S_oeis_a181477

/-- Degree four is the worked example in the OEIS entry. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a181477.main) := by
  intro h
  have coefficient : a (4-1) = 85 := by decide +kernel
  have count : monomials 4 = 220 := by decide +kernel
  exact (by decide : (85 : Nat) ≠ 220)
    (coefficient.symm.trans ((h 4 (by decide)).trans count))
