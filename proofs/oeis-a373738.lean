import OMAStatements.S_oeis_a373738
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open OMA.S_oeis_a373738

private abbrev q : ℕ := 65537
private abbrev primes : List ℕ := [q, 2]

private theorem binary_count {x : ℕ} (hx : 0 < x) :
    smoothCount [2] x = Nat.log 2 x + 1 := by
  rw [smoothCount]
  calc
    _ = ∑ _j ∈ Finset.range (Nat.log 2 x + 1), (1 : ℕ) := by
      apply Finset.sum_congr rfl
      intro j hj
      have h := Nat.pow_le_of_le_log hx.ne' (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
      have hp : 0 < x / 2 ^ j := Nat.div_pos h (by positivity)
      simp [smoothCount, hp.ne']
    _ = _ := by simp

private theorem binary_shift (t x : ℕ) (hx : 0 < x) :
    Nat.log 2 (x * 2 ^ t) = Nat.log 2 x + t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ, ← Nat.mul_assoc, Nat.log_mul_base (by decide) (by positivity), ih, Nat.add_assoc]

/-- Slice by the exponent of q. The remaining factor is a power of two. -/
private theorem slice (c m : ℕ) (hc : 0 < c) (hcq : c < q) :
    smoothCount primes (c * q ^ m) =
      ∑ j ∈ Finset.range (m + 1), (Nat.log 2 (c * q ^ (m - j)) + 1) := by
  have hlo : q ^ m ≤ c * q ^ m := by nlinarith [pow_pos (by decide : 0 < q) m]
  have hhi : c * q ^ m < q ^ (m + 1) := by
    rw [pow_succ, Nat.mul_comm c]; exact Nat.mul_lt_mul_of_pos_left hcq (by positivity)
  rw [show primes = q :: [2] from rfl, smoothCount, Nat.log_eq_of_pow_le_of_lt_pow hlo hhi]
  apply Finset.sum_congr rfl
  intro j hj
  have hle : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have heq : c * q ^ m / q ^ j = c * q ^ (m - j) := by
    apply Nat.div_eq_of_eq_mul_left (by positivity)
    rw [Nat.mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
  rw [heq, binary_count (by positivity)]

private theorem growth (m : ℕ) :
    smoothCount primes (32 * q ^ m) = smoothCount primes (2 * q ^ m) + 4 * (m + 1) := by
  rw [slice 32 m (by decide) (by decide), slice 2 m (by decide) (by decide)]
  calc
    _ = ∑ j ∈ Finset.range (m + 1), ((Nat.log 2 (2 * q ^ (m - j)) + 1) + 4) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [show 32 * q ^ (m - j) = (2 * q ^ (m - j)) * 2 ^ 4 by ring,
        binary_shift 4 _ (by positivity)]
    _ = _ := by rw [Finset.sum_add_distrib]; simp [Nat.mul_comm]

private theorem volume_formula (i m : ℕ) :
    volume primes (2 ^ i * q ^ m) =
      (1 + (i * Real.log 2 + m * Real.log q) / Real.log q) *
      (1 + (i * Real.log 2 + m * Real.log q) / Real.log 2) / 2 := by
  simp [volume, primes, Nat.cast_mul, Real.log_mul, Real.log_pow, q]

private theorem volume_growth (m : ℕ) :
    volume primes (32 * q ^ m) < volume primes (2 * q ^ m) + 4 * (m : ℝ) + 3 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq : 0 < Real.log q := Real.log_pos (by norm_num [q])
  have hratio : 14 * Real.log 2 < Real.log q := by
    have h := Real.log_lt_log (by norm_num : (0:ℝ) < 2 ^ 14)
      (by norm_num [q] : (2:ℝ)^14 < q)
    simpa [Real.log_pow] using h
  have delta : volume primes (32 * q ^ m) = volume primes (2 * q ^ m) +
      4 * (m : ℝ) + 2 + 14 * Real.log 2 / Real.log q := by
    have f := volume_formula 5 m
    have g := volume_formula 1 m
    norm_num only [Nat.reducePow, pow_one, Nat.cast_ofNat] at f g
    rw [f, g]
    field_simp [h2.ne', hq.ne']
    ring_nf
  have small : 14 * Real.log 2 / Real.log q < 1 :=
    (div_lt_one hq).mpr hratio
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a373738.main) := by
  intro h
  obtain ⟨N, eventual⟩ := h primes (by decide) (by
    intro p hp
    simp only [primes, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> norm_num [q]) (by decide)
  let m := N + 1
  have large : N ≤ q ^ m := by
    exact (Nat.le_succ N).trans ((Nat.lt_pow_self (by decide : 1 < q)).le)
  have support (t : ℕ) :
      (2 ^ (t+1) * q ^ m).primeFactors = primes.toFinset := by
    rw [Nat.primeFactors_mul (by positivity) (by positivity), Nat.primeFactors_pow_succ]
    have hp : Nat.Prime q := by norm_num [q]
    simp [m, Nat.primeFactors_pow_succ, primes, hp.primeFactors, Nat.prime_two.primeFactors]
    decide
  have h₁ := eventual (2 * q ^ m) (by omega) (by simpa using support 0)
  have h₂ := eventual (32 * q ^ m) (by omega) (by simpa using support 4)
  have g := growth m
  have g' : (smoothCount primes (32 * q ^ m) : ℝ) =
      (smoothCount primes (2 * q ^ m) : ℝ) + 4 * ((m:ℝ) + 1) := by exact_mod_cast g
  have lo := Int.floor_le (volume primes (32 * q ^ m))
  have hi := Int.lt_floor_add_one (volume primes (2 * q ^ m))
  rw [← h₂] at lo
  rw [← h₁] at hi
  push_cast at lo hi
  linarith [volume_growth m]
