import OMAStatements.S_oeis_a250128

open OMA.S_oeis_a250128

private theorem history_succ (n : Nat) : history (n + 1) = a (n + 1) :: history n := by
  rfl

private theorem column_total (n : Nat) :
    a (n + 2) = firstRow (n + 2) + 3 * weightedRows (history n) := by
  rfl

private theorem shift_weights (n : Nat) :
    weightedRows (history (n + 1)) = 2 * weightedRows (history n) + a (n + 1) + a n := by
  cases n with
  | zero => decide
  | succ n =>
    rw [history_succ (n + 1), history_succ n]
    simp only [weightedRows, geometricSum]
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a250128.main := by
  intro n
  have h := column_total n
  rw [column_total (n + 1), shift_weights]
  change 2 * firstRow (n + 2) + 3 * _ = _
  omega
