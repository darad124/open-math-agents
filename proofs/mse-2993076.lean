import OMAStatements.S_mse_2993076
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open OMA.S_mse_2993076

private theorem rates : thinRate = alpha ∧ fatRate = 1-alpha := by
  have sq := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  have pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have t : thinProjection = (Real.sqrt 5-1)/4 := by
    unfold thinProjection
    rw [Real.cos_two_mul, Real.cos_pi_div_five]
    nlinarith
  have f : fatProjection = (1+Real.sqrt 5)/4 := by
    simp [fatProjection, Real.cos_pi_sub, Real.cos_pi_div_five]
  have h : (Real.sqrt 5-1)/4+(1+Real.sqrt 5)/4 ≠ 0 := by linarith
  unfold thinRate fatRate alpha
  rw [t,f]
  constructor <;> apply (div_eq_iff h).mpr <;> nlinarith

private theorem irr : Irrational alpha := by
  have h := (show Nat.Prime 5 by decide).irrational_sqrt
  simpa [alpha] using (h.ratCast_sub (5 : ℚ)).div_ratCast (q := 10) (by decide)

private theorem phaseHit (x d : ℝ) (hd : 0 < d) :
    ∃ (n : ℕ) (k : ℤ) (y : ℝ), x < y ∧ y < x+d ∧ alpha * n = y + k := by
  have hz : DenseRange (fun j : ℤ => j • (alpha : AddCircle (1 : ℝ))) :=
    AddCircle.denseRange_zsmul_coe_iff.mpr (by simpa using irr)
  have : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩
  have hn := (denseRange_zsmul_iff_nsmul (x := (alpha : AddCircle (1 : ℝ)))).mp hz
  have hop : IsOpenMap (fun t : ℝ => (t : AddCircle (1 : ℝ))) :=
    QuotientAddGroup.isOpenMap_coe
  obtain ⟨n,y,hy,he⟩ := hn.exists_mem_open (hop _ isOpen_Ioo)
    ((Set.nonempty_Ioo.mpr (show x < x+d by linarith)).image _)
  have he' : ((alpha * (n : ℝ) - y : ℝ) : AddCircle (1 : ℝ)) = 0 := by
    rw [QuotientAddGroup.mk_sub, sub_eq_zero, mul_comm, ← nsmul_eq_mul]
    simpa using he.symm
  obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp he'
  rw [zsmul_eq_mul, mul_one] at hk
  exact ⟨n,k,y,hy.1,hy.2,by linarith⟩

private theorem stable (a x : ℝ) (L : ℕ) :
    ∃ d : ℝ, 0 < d ∧ ∀ y : ℝ, x ≤ y → y < x+d →
      ∀ i : ℕ, i ≤ L → ⌊y+a*i⌋ = ⌊x+a*i⌋ := by
  have oneTerm (i : ℕ) : ∃ d : ℝ, 0 < d ∧ ∀ y : ℝ, x ≤ y → y < x+d →
      ⌊y+a*i⌋ = ⌊x+a*i⌋ := by
    let t := x + a*i
    have lo := Int.floor_le t
    have hi := Int.lt_floor_add_one t
    refine ⟨⌊t⌋+1-t,by linarith,?_⟩
    intro y h1 h2
    apply Int.floor_eq_iff.mpr
    change (⌊t⌋ : ℝ) ≤ y+a*i ∧ y+a*i < (⌊t⌋ : ℝ)+1
    dsimp [t] at *
    constructor <;> linarith
  induction L with
  | zero =>
    obtain ⟨d,hd,h⟩ := oneTerm 0
    exact ⟨d,hd,fun y h1 h2 i hi => by simpa [show i = 0 by omega] using h y h1 h2⟩
  | succ L ih =>
    obtain ⟨d,hd,h⟩ := ih
    obtain ⟨e,he,k⟩ := oneTerm (L+1)
    refine ⟨min d e, lt_min hd he, ?_⟩
    intro y h1 h2 i hi
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact k y h1 (by linarith [min_le_right d e])
    · exact h y h1 (by linarith [min_le_left d e]) i (by omega)

private theorem crossDigit (a g : ℝ) (m : ℤ) (ha : 0 < a) (hb : a < 1)
    (hend : ∀ k : ℤ, a * (m+1) + g ≠ k) :
    crosses a g m ↔ ⌊a * (m+1) + g⌋ - ⌊a*m+g⌋ = 1 := by
  let x := a*m+g
  let y := a*(m+1)+g
  have hl := Int.floor_le x
  have hu := Int.lt_floor_add_one x
  have hl' : (⌊y⌋ : ℝ) < y := lt_of_le_of_ne (Int.floor_le y) (hend _).symm
  have hy : y=x+a := by dsimp [x,y]; ring
  have geom : crosses a g m ↔ ∃ k : ℤ, x < k ∧ (k : ℝ) < y := by
    constructor
    · rintro ⟨t,ht,ht',k,hk⟩
      exact ⟨k, by dsimp [x]; nlinarith [mul_lt_mul_of_pos_left ht ha],
        by dsimp [y]; nlinarith [mul_lt_mul_of_pos_left ht' ha]⟩
    · rintro ⟨k,h1,h2⟩
      refine ⟨(k-g)/a, (lt_div_iff₀ ha).mpr ?_, (div_lt_iff₀ ha).mpr ?_, k, ?_⟩
      · dsimp [x] at h1
        linarith
      · dsimp [y] at h2
        linarith
      · field_simp
        ring
  rw [geom]
  change (∃ k : ℤ, x < k ∧ (k : ℝ) < y) ↔ ⌊y⌋-⌊x⌋=1
  constructor
  · rintro ⟨k,h1,h2⟩
    have hk : ⌊x⌋ < k := Int.floor_lt.mpr h1
    have hk' : k ≤ ⌊y⌋ := Int.le_floor.mpr h2.le
    have hbound : ⌊y⌋ < ⌊x⌋+2 := Int.floor_lt.mpr (by push_cast; linarith)
    omega
  · intro h
    refine ⟨⌊y⌋, ?_, hl'⟩
    rw [show ⌊y⌋ = ⌊x⌋+1 by omega]
    push_cast
    exact hu

private theorem endpointNonint (g : ℚ) (hg : 0 < g) (hg' : g < 1) (m k : ℤ) :
    alpha*m + g ≠ k := by
  by_cases hm : m = 0
  · subst m
    simp only [Int.cast_zero, mul_zero, zero_add]
    intro h
    have h1 : (0 : ℝ) < g := by exact_mod_cast hg
    have h2 : (g : ℝ) < 1 := by exact_mod_cast hg'
    rw [h] at h1 h2
    have : (0 : ℤ) < k := by exact_mod_cast h1
    have : k < (1 : ℤ) := by exact_mod_cast h2
    omega
  · exact ((irr.mul_intCast hm).add_ratCast g).ne_int k

private theorem complementFloor (g : ℚ) (hg : 0 < g) (hg' : g < 1) (m : ℤ) :
    ⌊(1-alpha)*m - g⌋ = m-1-⌊alpha*m+g⌋ := by
  let x := alpha*m+g
  have hl : (⌊x⌋ : ℝ) < x :=
    lt_of_le_of_ne (Int.floor_le x) (endpointNonint g hg hg' m _).symm
  have hu := Int.lt_floor_add_one x
  apply Int.floor_eq_iff.mpr
  push_cast
  dsimp [x] at *
  constructor <;> linarith

theorem OMA.solution : type_of% @OMA.S_mse_2993076.main := by
  rw [rates.1, rates.2]
  intro g hg hg' m L
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have pos := Real.sqrt_nonneg (5:ℝ)
  have ha : 0 < alpha := by unfold alpha; nlinarith
  have hb : alpha < 1 := by unfold alpha; linarith
  let x := alpha*m+g
  obtain ⟨d,hd,hs⟩ := stable alpha x L
  obtain ⟨n,k,y,h1,h2,hn⟩ := phaseHit (x-alpha) d hd
  have align (i : ℕ) (hi : i ≤ L) :
      ⌊alpha*((n:ℝ)+i+1)⌋ = ⌊alpha*((m:ℝ)+i)+g⌋+k := by
    have h := hs (y+alpha) (by linarith) (by linarith) i hi
    rw [show alpha*((n:ℝ)+i+1) = (y+alpha+alpha*i)+k by linarith [hn],
      Int.floor_add_intCast, h]
    dsimp [x]
    ring_nf
  refine ⟨n, ?_⟩
  intro i hi
  let j : ℤ := m+i
  have digit : fibonacciDigit (n+i) = ⌊alpha*(j+1)+g⌋-⌊alpha*j+g⌋ := by
    have h0 := align i (by omega)
    have hnext := align (i+1) (by omega)
    unfold fibonacciDigit
    dsimp [j]
    push_cast at *
    convert (show ⌊alpha*((n:ℝ)+i+1+1)⌋ - ⌊alpha*((n:ℝ)+i+1)⌋ =
        ⌊alpha*((m:ℝ)+i+1)+g⌋-⌊alpha*((m:ℝ)+i)+g⌋ from ?_) using 2 <;> try ring_nf
    ring_nf at hnext h0 ⊢
    omega
  have neA : ∀ k : ℤ, alpha*((j:ℝ)+1)+g ≠ k := by
    intro k
    simpa using endpointNonint g hg hg' (j+1) k
  have neB : ∀ k : ℤ, (1-alpha)*((j:ℝ)+1)+(-g) ≠ k := by
    intro k h
    apply neA (j+1-k)
    push_cast
    linarith
  constructor
  · rw [digit]
    exact crossDigit alpha g j ha hb neA
  · rw [digit, crossDigit (1-alpha) (-g) j (by linarith) (by linarith) neB]
    simp only [← sub_eq_add_neg]
    have e := complementFloor g hg hg' (j+1)
    push_cast at e
    rw [e, complementFloor g hg hg' j]
    omega
