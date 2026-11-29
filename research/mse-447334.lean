import OMAStatements.S_mse_447334
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open OMA.S_mse_447334

private theorem existsRadius (n : ℕ) (h : 0 < n) : ∃ d, works n d := by
  exact ⟨n, fun m hm => ⟨1,m,by omega,by omega,by omega,by omega,le_rfl,by omega,by simp⟩⟩

private theorem radiusWorks {n : ℕ} (hn : 0 < n) : works n (radius n) := by
  classical
  simpa [radius, existsRadius n hn] using Nat.find_spec (existsRadius n hn)

private theorem squareBound {n : ℕ} (hn : 0 < n) : radius n ≤ 2*n.sqrt := by
  classical
  simp only [radius, dif_pos (existsRadius n hn)]
  apply Nat.find_min'
  intro m hm
  let s := n.sqrt
  have hs : 0 < s := Nat.sqrt_pos.mpr hn
  let q := (m-1)/s
  have hdiv := Nat.mod_add_div (m-1) s
  have hmod := Nat.mod_lt (m-1) hs
  refine ⟨s*s,1+s*q,by positivity,Nat.sqrt_le _,?_,by omega,?_,?_,?_⟩
  · have := Nat.sqrt_le_add n
    dsimp [s]
    omega
  · dsimp [q]
    omega
  · dsimp [q,s] at *
    omega
  · have hc : s.Coprime (1+s*q) := (Nat.coprime_add_mul_left_right _ _ _).mpr (by simp)
    simpa [pow_two] using hc.pow_left 2

private theorem largeCRT {ι : Type} [Fintype ι] (p f : ι → ℕ)
    (hp : ∀ i, (p i).Prime) (inj : Function.Injective p) (b : ℕ) :
    ∃ x ≥ b, ∀ i, x ≡ f i [MOD p i] := by
  classical
  let M := ∏ i, p i
  have hM : 0 < M := Finset.prod_pos (fun i _ => (hp i).pos)
  have pair : Set.Pairwise (↑(Finset.univ : Finset ι)) (fun i j => (p i).Coprime (p j)) := by
    intro i _ j _ hij
    exact ((hp i).coprime_iff_not_dvd).mpr (fun h => hij (inj ((Nat.prime_dvd_prime_iff_eq (hp i) (hp j)).mp h)))
  let c := Nat.chineseRemainderOfFinset f p Finset.univ (fun i _ => (hp i).ne_zero) pair
  refine ⟨c.val + b*M,by nlinarith,?_⟩
  intro i
  have hd : p i ∣ M := Finset.dvd_prod_of_mem p (Finset.mem_univ i)
  have hm : b*M ≡ 0 [MOD p i] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd b)
  simpa using (c.property i (Finset.mem_univ i)).add hm

private theorem largeRadius (k : ℕ) : ∃ n : ℕ, 0 < n ∧ k < radius n := by
  let I := Fin (k+1) × Fin (k+1)
  let p : I → ℕ := fun ij => Nat.nth Nat.Prime (Nat.pair ij.1.val ij.2.val)
  have hp (i : I) : (p i).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have inj : Function.Injective p := by
    intro i j h
    obtain ⟨h₁,h₂⟩ := Nat.pair_eq_pair.mp (Nat.nth_injective Nat.infinite_setOfPred_prime h)
    exact Prod.ext (Fin.ext h₁) (Fin.ext h₂)
  obtain ⟨n,hn,hnmod⟩ := largeCRT p (fun ij => ij.1.val) hp inj (k+1)
  obtain ⟨m,hm,hmmod⟩ := largeCRT p (fun ij => ij.2.val) hp inj n
  refine ⟨n,by omega,?_⟩
  by_contra! h
  obtain ⟨a,b,_,ha,han,_,hb,hbm,hcop⟩ := radiusWorks (show 0 < n by omega) m hm
  let i : I := (⟨n-a,by omega⟩, ⟨m-b,by omega⟩)
  have h₁ : p i ∣ n-(n-a) := (hnmod i).symm.dvd'
  have h₂ : p i ∣ m-(m-b) := (hmmod i).symm.dvd'
  exact Nat.Prime.not_coprime_iff_dvd.mpr
    ⟨p i,hp i,by simpa [Nat.sub_sub_self ha] using h₁,by simpa [Nat.sub_sub_self hb] using h₂⟩ hcop

theorem OMA.S_mse_447334.checkedQualitativeBounds : qualitativeBounds := by
  refine ⟨largeRadius, ?_⟩
  intro k
  refine ⟨(2*k+1)^2, ?_⟩
  intro n hn
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hs : 2*k+1 ≤ n.sqrt := Nat.le_sqrt'.mpr hn
  have h1 := Nat.mul_le_mul_left k (squareBound hn')
  have h2 := Nat.mul_le_mul_right n.sqrt (show 2*k ≤ n.sqrt by omega)
  have h3 := Nat.sqrt_le n
  nlinarith
