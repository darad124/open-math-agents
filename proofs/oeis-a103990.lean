import OMAStatements.S_oeis_a103990
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open OMA.S_oeis_a103990

private theorem reg0 (j : Nat) : regular 0 j = if j = 0 then 1 else (j : ℚ) := by
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    cases j with
    | zero => decide +kernel
    | succ j =>
      rw [regular, ih]
      simp [boundary]
      field_simp

private theorem reg1 (j : Nat) : regular 1 j = -2 / ((j : ℚ)+1) := by
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    simp [regular, boundary, ih]
    field_simp
    ring

private theorem regHigh (i j : Nat) : regular (i+2) j = 0 := by
  induction j with
  | zero => simp [regular, boundary]
  | succ j ih => simp [regular, boundary, ih]

private def p0 (j : ℚ) := j*(1-j)/3-2*j/(j+1)
private def p1 (j : ℚ) := (3*j^3+23*j^2+70*j+48)/(6*(j+2)*(j+3))
private def p2 (j : ℚ) := -2*(3*j+20)/(3*(j+4)*(j+5))

private theorem pole0 (j : Nat) : pole 0 j = p0 j := by
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    simp [pole, ih, lower, reg0, reg1, p0]
    field_simp
    ring

private theorem pole1 (j : Nat) : pole 1 j = p1 j := by
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    simp [pole, ih, lower, reg0, reg1, regHigh, p1]
    field_simp
    ring

private theorem pole2 (j : Nat) : pole 2 j = p2 j := by
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    simp [pole, ih, lower, reg1, regHigh, p2]
    field_simp
    ring

private theorem poleHigh (i j : Nat) : pole (i+3) j = 0 := by
  induction j with
  | zero => simp [pole, lower, regHigh, show i+3-1 = i+2 by omega]
  | succ j ih => simp [pole, ih, lower, regHigh, show i+3-1 = i+2 by omega]

theorem OMA.solution : type_of% @OMA.S_oeis_a103990.main := by
  intro n hn
  obtain _ | n := n
  · omega
  obtain _ | n := n
  · decide +kernel
  simp only [endpoint, Finset.sum_range_succ', Nat.choose_zero_right, Nat.choose_one_right,
    poleHigh, mul_zero, Finset.sum_const_zero, zero_add, pole0, pole1,
    Nat.cast_succ, Nat.cast_mul, p0, p1]
  simp
  simp only [pole2, p2, Nat.cast_choose_two, Nat.cast_add, Nat.cast_ofNat, Nat.cast_mul]
  push_cast
  field_simp
  ring
