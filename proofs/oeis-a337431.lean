import OMAStatements.S_oeis_a337431

open OMA.S_oeis_a337431

private theorem certify {n : Nat} (fs : List Nat) (product : fs.prod = n)
    (primes : ∀ r ∈ fs, Nat.Prime r) (bound : ∀ r ∈ fs, r ≤ 131071)
    (hn : n ≠ 0) (divides : 131071 ∣ n) : largest n 131071 := by
  refine ⟨by norm_num, divides, ?_⟩
  intro q hq hdiv
  have hperm := Nat.primeFactorsList_unique product primes
  exact bound q (hperm.mem_iff.mpr ((Nat.mem_primeFactorsList hn).mpr ⟨hq,hdiv⟩))

private theorem first : largest (2^68-1) 131071 := by
  apply certify [3,5,137,953,26317,43691,131071] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h|h|h|h|h|h|h <;> subst r <;> norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    omega
  · decide
  · decide

private theorem later : largest (2^102-1) 131071 := by
  apply certify [3,3,7,103,307,2143,2857,6529,11119,43691,131071] (by decide)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h|h|h|h|h|h|h|h|h|h|h <;> subst r <;> norm_num
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    omega
  · decide
  · decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a337431.main) := by
  intro h
  obtain ⟨p, hp, small⟩ := (h 68 (by decide) (by decide)).mpr
    ⟨102, by decide, 131071, first, later⟩
  have upper := first.2.2 p hp.1 hp.2.1
  have lower := small 354689 (by norm_num) (by decide)
  omega
