import OMAStatements.S_oeis_a348032

open OMA.S_oeis_a348032

/-- The initial 1 explicitly listed in A323653 has divisor d = 1. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a348032.main) := by
  intro h
  have hm : multiperfect 1 := ⟨by decide, by decide⟩
  exact (h 1 ⟨hm, hm⟩).2 ⟨1, by decide, rfl⟩
