import OMAStatements.S_mo_509079
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Module.MinimalAxioms
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Module.PUnit

/-!
# A Fac-prime module over a representation-finite real algebra

The counterexample is the left module given by the real-linear identity from ℂ to ℂ
for the triangular real algebra with diagonal ℝ and ℂ and lower-left entry ℂ.
The two diagonal idempotents identify every left module with a real-to-complex linear
map. Every indecomposable finitely generated module is one of the four standard types
for this valued quiver. The identity representation is indecomposable and Fac-prime,
and its real source has two distinct maximal submodules after adjoining the full sink.

Source: https://mathoverflow.net/questions/509079
The four representation types are also described by Bernhard Keller, section 2.2,
https://arxiv.org/abs/0807.1960.
-/

noncomputable section

namespace FacBridge

open MulOpposite
open OMA.S_mo_509079

instance : Module (ℝ × ℂ) ℂ :=
  Module.compHom ℂ (RingHom.snd ℝ ℂ)

private def rightHom : (ℝ × ℂ)ᵐᵒᵖ →+* ℂ :=
  ((algebraMap ℝ ℂ).comp (RingHom.fst ℝ ℂ)).fromOpposite
    (fun _ _ => mul_comm _ _)

instance : Module (ℝ × ℂ)ᵐᵒᵖ ℂ := Module.compHom ℂ rightHom

instance : SMulCommClass (ℝ × ℂ) (ℝ × ℂ)ᵐᵒᵖ ℂ where
  smul_comm r s z := by
    change r.2 * (rightHom s * z) = rightHom s * (r.2 * z)
    ring

abbrev A := TrivSqZeroExt (ℝ × ℂ) ℂ

def diag (r : ℝ) (c : ℂ) : A := TrivSqZeroExt.inl (r, c)
def off (c : ℂ) : A := TrivSqZeroExt.inr c

@[simp] lemma diag_mul_diag (r s : ℝ) (c d : ℂ) :
    diag r c * diag s d = diag (r*s) (c*d) := by
  exact (TrivSqZeroExt.inl_mul _ _ _).symm

@[simp] lemma diag_mul_off (r : ℝ) (c d : ℂ) :
    diag r c * off d = off (c*d) := by
  apply TrivSqZeroExt.ext <;>
    simp [diag, off, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_mul]
  rfl

@[simp] lemma off_mul_diag (r : ℝ) (c d : ℂ) :
    off d * diag r c = off ((r : ℂ)*d) := by
  apply TrivSqZeroExt.ext <;>
    simp [diag, off, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_mul]
  rfl

@[simp] lemma off_mul_off (c d : ℂ) : off c * off d = 0 :=
  TrivSqZeroExt.inr_mul_inr _ _ _

@[simp] lemma diag_add_diag (r s : ℝ) (c d : ℂ) :
    diag r c + diag s d = diag (r+s) (c+d) :=
  (TrivSqZeroExt.inl_add _ _ _).symm

@[simp] lemma off_add_off (c d : ℂ) : off c + off d = off (c+d) :=
  (TrivSqZeroExt.inr_add _ _ _).symm

@[simp] lemma diag_one_one : diag 1 1 = (1 : A) := rfl
@[simp] lemma diag_zero_zero : diag 0 0 = (0 : A) := rfl
@[simp] lemma off_zero : off 0 = (0 : A) := rfl

lemma diag_add_off (a : A) : diag a.fst.1 a.fst.2 + off a.snd = a := by
  apply TrivSqZeroExt.ext <;> simp [diag, off]

private def realMap : ℝ →+* A where
  toFun r := diag r (r : ℂ)
  map_one' := by simp
  map_zero' := by simp
  map_mul' r s := by simp
  map_add' r s := by simp

private lemma real_smul_eq_mul (r : ℝ) (a : A) : r • a = diag r (r : ℂ) * a := by
  apply TrivSqZeroExt.ext
  · apply Prod.ext
    · rfl
    · rfl
  · change (r : ℂ) * a.snd = (r : ℂ) * a.snd + (a.fst.1 : ℂ) * 0
    simp

instance : Algebra ℝ A where
  algebraMap := realMap
  smul := (· • ·)
  commutes' r a := by
    rw [show realMap r = diag r (r : ℂ) from rfl, ← diag_add_off a]
    rw [mul_add, add_mul]
    simp [mul_comm]
  smul_def' := real_smul_eq_mul

@[simp] lemma real_algebraMap (r : ℝ) : algebraMap ℝ A r = diag r (r : ℂ) := rfl

instance : FiniteDimensional ℝ A := by
  let f : A →ₗ[ℝ] (ℝ × ℂ) × ℂ :=
    { toFun := fun a => (a.fst, a.snd)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact FiniteDimensional.of_injective f fun x y h =>
    TrivSqZeroExt.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

abbrev e : A := diag 1 0
abbrev e' : A := diag 0 1

@[simp] lemma e_mul_e : e * e = e := by simp [e]
@[simp] lemma e'_mul_e' : e' * e' = e' := by simp [e']
@[simp] lemma e_mul_e' : e * e' = 0 := by simp [e, e']
@[simp] lemma e'_mul_e : e' * e = 0 := by simp [e, e']
@[simp] lemma e_add_e' : e + e' = 1 := by simp [e, e']


def realCorner : ℝ →ₙ+* A where
  toFun r := diag r 0
  map_zero' := rfl
  map_add' r s := by simp
  map_mul' r s := by simp

def complexCorner : ℂ →ₙ+* A where
  toFun c := diag 0 c
  map_zero' := rfl
  map_add' r s := by simp
  map_mul' r s := by simp

@[simp] lemma realCorner_apply (r : ℝ) : realCorner r = diag r 0 := rfl
@[simp] lemma complexCorner_apply (c : ℂ) : complexCorner c = diag 0 c := rfl

section AbstractModule

variable (N : Type) [AddCommGroup N] [Module A N]

/-- The range of an idempotent action, described as its fixed points. -/
def cut (e : A) : AddSubgroup N where
  carrier := {x | e • x = x}
  zero_mem' := smul_zero _
  add_mem' {a b} ha hb := (smul_add e a b).trans (congrArg₂ (· + ·) ha hb)
  neg_mem' {a} ha := (smul_neg e a).trans (congrArg Neg.neg ha)

@[simp] lemma cut_condition {e : A} (x : cut N e) : e • x.val = x.val := x.property

private abbrev cutAction {K : Type} [Ring K] (r : K →ₙ+* A) :
    SMul K (cut N (r 1)) where
  smul k x := ⟨r k • x.val, by
    change r 1 • (r k • x.val) = r k • x.val
    rw [← mul_smul, ← map_mul, one_mul]⟩

private abbrev cutModule {K : Type} [Ring K] (r : K →ₙ+* A) :
    Module K (cut N (r 1)) := by
  letI := cutAction N r
  exact {
    one_smul := fun x => Subtype.ext (cut_condition N x)
    mul_smul := fun a b x => Subtype.ext (by change r (a*b) • x.val = r a • r b • x.val; rw [map_mul, mul_smul])
    smul_zero := fun a => Subtype.ext (smul_zero (r a))
    smul_add := fun a x y => Subtype.ext (smul_add (r a) x.val y.val)
    add_smul := fun a b x => Subtype.ext (by change r (a+b) • x.val = r a • x.val + r b • x.val; rw [map_add, add_smul])
    zero_smul := fun x => Subtype.ext (by change r 0 • x.val = 0; rw [map_zero, zero_smul]) }

abbrev V := cut N e
abbrev W := cut N e'

instance : Module ℝ (V N) := cutModule N realCorner
instance : Module ℂ (W N) := cutModule N complexCorner
instance : Module ℝ (W N) := Module.complexToReal (W N)
instance : IsScalarTower ℝ ℂ (W N) :=
  ⟨fun r c w => by
    change (algebraMap ℝ ℂ r * c) • w = (algebraMap ℝ ℂ r) • c • w
    rw [mul_smul]⟩

@[simp] lemma v_smul (r : ℝ) (x : V N) : (r • x).val = diag r 0 • x.val := rfl
@[simp] lemma w_smul (c : ℂ) (x : W N) : (c • x).val = diag 0 c • x.val := rfl
@[simp] lemma w_real_smul (r : ℝ) (x : W N) : (r • x).val = diag 0 (r : ℂ) • x.val := rfl

def vProj (x : N) : V N := ⟨e • x, by
  change e • (e • x) = e • x
  rw [← mul_smul, e_mul_e]⟩
def wProj (x : N) : W N := ⟨e' • x, by
  change e' • (e' • x) = e' • x
  rw [← mul_smul, e'_mul_e']⟩

@[simp] lemma vProj_coe (x : N) : (vProj N x).val = e • x := rfl
@[simp] lemma wProj_coe (x : N) : (wProj N x).val = e' • x := rfl

def arrow : V N →ₗ[ℝ] W N where
  toFun x := ⟨off 1 • x.val, by
    change e' • (off 1 • x.val) = off 1 • x.val
    rw [← mul_smul, diag_mul_off, one_mul]⟩
  map_add' x y := Subtype.ext (smul_add (off 1) x.val y.val)
  map_smul' r x := Subtype.ext (by
    simp only [v_smul, w_real_smul, RingHom.id_apply]
    change off 1 • (diag r 0 • x.val) = diag 0 (r : ℂ) • (off 1 • x.val)
    simp [← mul_smul])

@[simp] lemma arrow_coe (x : V N) : (arrow N x).val = off 1 • x.val := rfl

end AbstractModule

section Representation

variable {V₀ W₀ : Type} [AddCommGroup V₀] [Module ℝ V₀]
  [AddCommGroup W₀] [Module ℝ W₀] [Module ℂ W₀] [IsScalarTower ℝ ℂ W₀]

def Rep (_f : V₀ →ₗ[ℝ] W₀) := V₀ × W₀

instance (f : V₀ →ₗ[ℝ] W₀) : AddCommGroup (Rep f) :=
  inferInstanceAs (AddCommGroup (V₀ × W₀))

def bundle (f : V₀ →ₗ[ℝ] W₀) (v : V₀) (w : W₀) : Rep f := (v,w)
def src {f : V₀ →ₗ[ℝ] W₀} (x : Rep f) : V₀ := (show V₀ × W₀ from x).1
def dst {f : V₀ →ₗ[ℝ] W₀} (x : Rep f) : W₀ := (show V₀ × W₀ from x).2

@[simp] lemma src_bundle (f : V₀ →ₗ[ℝ] W₀) (v : V₀) (w : W₀) :
    src (bundle f v w) = v := rfl
@[simp] lemma dst_bundle (f : V₀ →ₗ[ℝ] W₀) (v : V₀) (w : W₀) :
    dst (bundle f v w) = w := rfl

lemma rep_ext {f : V₀ →ₗ[ℝ] W₀} {x y : Rep f} (h₁ : src x = src y)
    (h₂ : dst x = dst y) : x = y := Prod.ext h₁ h₂

instance (f : V₀ →ₗ[ℝ] W₀) : SMul A (Rep f) where
  smul a x := bundle f (a.fst.1 • src x) (a.snd • f (src x) + a.fst.2 • dst x)

@[simp] lemma src_smul {f : V₀ →ₗ[ℝ] W₀} (a : A) (x : Rep f) :
    src (a • x) = a.fst.1 • src x := rfl
@[simp] lemma dst_smul {f : V₀ →ₗ[ℝ] W₀} (a : A) (x : Rep f) :
    dst (a • x) = a.snd • f (src x) + a.fst.2 • dst x := rfl
@[simp] lemma src_zero (f : V₀ →ₗ[ℝ] W₀) : src (0 : Rep f) = 0 := rfl
@[simp] lemma dst_zero (f : V₀ →ₗ[ℝ] W₀) : dst (0 : Rep f) = 0 := rfl
@[simp] lemma src_add {f : V₀ →ₗ[ℝ] W₀} (x y : Rep f) :
    src (x + y) = src x + src y := rfl
@[simp] lemma dst_add {f : V₀ →ₗ[ℝ] W₀} (x y : Rep f) :
    dst (x + y) = dst x + dst y := rfl

@[simp] lemma mul_fst_left (a b : A) : (a*b).fst.1 = a.fst.1 * b.fst.1 := rfl
@[simp] lemma mul_fst_right (a b : A) : (a*b).fst.2 = a.fst.2 * b.fst.2 := rfl
@[simp] lemma mul_snd (a b : A) : (a*b).snd = a.fst.2 * b.snd + (b.fst.1 : ℂ) * a.snd := rfl

instance (f : V₀ →ₗ[ℝ] W₀) : Module A (Rep f) := Module.ofMinimalAxioms
  (fun a x y => by apply rep_ext <;> simp [smul_add] <;> abel)
  (fun a b x => by apply rep_ext <;> simp [add_smul] <;> abel)
  (fun a b x => by
    apply rep_ext
    · simp [mul_smul]
    · simp only [dst_smul, src_smul, mul_fst_right, mul_snd, add_smul, mul_smul, map_smul,
        smul_add, ← algebraMap_smul ℂ (b.fst.1) (f (src x))]
      rw [smul_comm (b.fst.1 : ℂ) a.snd]
      simp only [show ∀ r : ℝ, (algebraMap ℝ ℂ) r = (r : ℂ) from fun _ => rfl]
      abel)
  (fun x => by apply rep_ext <;> simp)

end Representation

section AbstractEquiv

variable (N : Type) [AddCommGroup N] [Module A N]

def toRep : N ≃ₗ[A] Rep (arrow N) where
  toFun x := bundle (arrow N) (vProj N x) (wProj N x)
  invFun x := (src x).val + (dst x).val
  left_inv x := by
    change e • x + e' • x = x
    rw [← add_smul, e_add_e', one_smul]
  right_inv x := by
    have h₁ : e • (dst x).val = 0 := by
      rw [← cut_condition N (dst x), ← mul_smul, e_mul_e', zero_smul]
    have h₂ : e' • (src x).val = 0 := by
      rw [← cut_condition N (src x), ← mul_smul, e'_mul_e, zero_smul]
    apply rep_ext
    · apply Subtype.ext
      simp only [src_bundle, vProj_coe, smul_add, cut_condition, h₁, add_zero]
    · apply Subtype.ext
      simp only [dst_bundle, wProj_coe, smul_add, cut_condition, h₂, zero_add]
  map_add' x y := by
    apply rep_ext
    · exact Subtype.ext (smul_add e x y)
    · exact Subtype.ext (smul_add e' x y)
  map_smul' a x := by
    have ha := diag_add_off a
    conv_lhs => rw [← ha]
    apply rep_ext
    · apply Subtype.ext
      simp only [src_bundle, src_smul, v_smul, vProj_coe, RingHom.id_apply]
      simp [← mul_smul, mul_add, e]
    · apply Subtype.ext
      simp only [dst_bundle, dst_smul, src_bundle, w_smul, vProj_coe, wProj_coe,
        arrow_coe, RingHom.id_apply]
      simp [← mul_smul, mul_add, e, e', add_smul, add_comm]

end AbstractEquiv

section Subrep

variable {V₀ W₀ : Type} [AddCommGroup V₀] [Module ℝ V₀]
  [AddCommGroup W₀] [Module ℝ W₀] [Module ℂ W₀] [IsScalarTower ℝ ℂ W₀]
  (f : V₀ →ₗ[ℝ] W₀)

def componentSubmodule (P : Submodule ℝ V₀) (Q : Submodule ℂ W₀)
    (h : ∀ x ∈ P, f x ∈ Q) : Submodule A (Rep f) where
  carrier := {x | src x ∈ P ∧ dst x ∈ Q}
  zero_mem' := ⟨P.zero_mem, Q.zero_mem⟩
  add_mem' hx hy := ⟨P.add_mem hx.1 hy.1, Q.add_mem hx.2 hy.2⟩
  smul_mem' a x hx :=
    ⟨P.smul_mem a.fst.1 hx.1, Q.add_mem (Q.smul_mem a.snd (h _ hx.1)) (Q.smul_mem a.fst.2 hx.2)⟩

@[simp] lemma mem_componentSubmodule (P : Submodule ℝ V₀) (Q : Submodule ℂ W₀)
    (h : ∀ x ∈ P, f x ∈ Q) (x : Rep f) :
    x ∈ componentSubmodule f P Q h ↔ src x ∈ P ∧ dst x ∈ Q := Iff.rfl

variable {V₁ W₁ : Type} [AddCommGroup V₁] [Module ℝ V₁]
  [AddCommGroup W₁] [Module ℝ W₁] [Module ℂ W₁] [IsScalarTower ℝ ℂ W₁]

def hom (g : V₁ →ₗ[ℝ] W₁) (a : V₀ →ₗ[ℝ] V₁) (b : W₀ →ₗ[ℂ] W₁)
    (h : ∀ v, b (f v) = g (a v)) : Rep f →ₗ[A] Rep g where
  toFun x := bundle g (a (src x)) (b (dst x))
  map_add' x y := by apply rep_ext <;> simp
  map_smul' x y := by apply rep_ext <;> simp [h]

instance [Module.Finite ℝ V₀] [Module.Finite ℝ W₀] : Module.Finite A (Rep f) := by
  letI : Module ℝ (Rep f) := Module.compHom (Rep f) (algebraMap ℝ A)
  haveI : IsScalarTower ℝ A (Rep f) :=
    ⟨fun r a x => by
      change (r • a) • x = (algebraMap ℝ A r) • a • x
      rw [real_smul_eq_mul, mul_smul, real_algebraMap]⟩
  let F : Rep f →ₗ[ℝ] V₀ × W₀ :=
    { toFun x := (src x, dst x)
      map_add' := fun _ _ => rfl
      map_smul' r x := by
        change (src ((algebraMap ℝ A r) • x), dst ((algebraMap ℝ A r) • x)) =
          (r • src x, r • dst x)
        rw [real_algebraMap]
        simp [diag]
        exact algebraMap_smul ℂ r (dst x) }
  haveI : Module.Finite ℝ (Rep f) :=
    FiniteDimensional.of_injective F fun _ _ h => rep_ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  exact Module.Finite.of_restrictScalars_finite ℝ A (Rep f)

end Subrep

section Finite

variable (N : Type) [AddCommGroup N] [Module A N]

private lemma diag_smul_cut_v (r : ℝ) (x : V N) :
    diag r (r : ℂ) • x.val = diag r 0 • x.val := by
  calc
    _ = diag r (r : ℂ) • (e • x.val) := congrArg _ (cut_condition N x).symm
    _ = _ := by rw [← mul_smul, diag_mul_diag]; simp

private lemma diag_smul_cut_w (r : ℝ) (x : W N) :
    diag r (r : ℂ) • x.val = diag 0 (r : ℂ) • x.val := by
  calc
    _ = diag r (r : ℂ) • (e' • x.val) := congrArg _ (cut_condition N x).symm
    _ = _ := by rw [← mul_smul, diag_mul_diag]; simp

instance [Module.Finite A N] : FiniteDimensional ℝ (V N) := by
  letI : Module ℝ N := Module.compHom N (algebraMap ℝ A)
  haveI : IsScalarTower ℝ A N :=
    ⟨fun r a x => by
      change (r • a) • x = (algebraMap ℝ A r) • a • x
      rw [real_smul_eq_mul, mul_smul, real_algebraMap]⟩
  letI : FiniteDimensional ℝ N := Module.Finite.trans (R := ℝ) A N
  let i : V N →ₗ[ℝ] N :=
    { toFun := Subtype.val
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => by
        change diag r 0 • x.val = diag r (r : ℂ) • x.val
        exact (diag_smul_cut_v N r x).symm }
  exact FiniteDimensional.of_injective i Subtype.val_injective

instance [Module.Finite A N] : FiniteDimensional ℝ (W N) := by
  letI : Module ℝ N := Module.compHom N (algebraMap ℝ A)
  haveI : IsScalarTower ℝ A N :=
    ⟨fun r a x => by
      change (r • a) • x = (algebraMap ℝ A r) • a • x
      rw [real_smul_eq_mul, mul_smul, real_algebraMap]⟩
  letI : FiniteDimensional ℝ N := Module.Finite.trans (R := ℝ) A N
  let i : W N →ₗ[ℝ] N :=
    { toFun := Subtype.val
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => by
        change diag 0 (r : ℂ) • x.val = diag r (r : ℂ) • x.val
        exact (diag_smul_cut_w N r x).symm }
  exact FiniteDimensional.of_injective i Subtype.val_injective

end Finite
end FacBridge

/-! Linear algebra used in the real-to-complex representation for MO-509079. -/
namespace RealComplexSubspace

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

private lemma split_smul (c : ℂ) (v : E) :
    c • v = c.re • v + Complex.I • (c.im • v) := by
  calc
    c • v = ((c.re:ℂ) + Complex.I * (c.im:ℂ)) • v := by
      rw [mul_comm Complex.I, Complex.re_add_im]
    _ = _ := by rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]

/-- The largest complex subspace contained in a real subspace. -/
def complexPart (U : Submodule ℝ E) : Submodule ℂ E where
  carrier := {x | x ∈ U ∧ Complex.I • x ∈ U}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx,hix⟩ ⟨hy,hiy⟩
    exact ⟨U.add_mem hx hy, by simpa using U.add_mem hix hiy⟩
  smul_mem' := by
    rintro c x ⟨hx,hix⟩
    have closed (a : ℂ) : a • x ∈ U := by
      rw [split_smul, smul_comm Complex.I]
      exact U.add_mem (U.smul_mem _ hx) (U.smul_mem _ hix)
    exact ⟨closed c, by rw [smul_smul]; exact closed _⟩

/-- A real independent family in the residual real subspace is complex independent. -/
theorem independent_over_complex {ι : Type*} [Fintype ι] (U : Submodule ℝ E)
    (hU : ∀ u ∈ U, Complex.I • u ∈ U → u = 0) (v : ι → E)
    (hv : ∀ i, v i ∈ U) (ind : LinearIndependent ℝ v) : LinearIndependent ℂ v := by
  rw [Fintype.linearIndependent_iff] at ind ⊢
  intro c hc i
  have member (a : ι → ℝ) : (∑ j, a j • v j) ∈ U :=
    U.sum_mem fun j _ => U.smul_mem _ (hv j)
  have relation : (∑ j, (c j).re • v j) + Complex.I • (∑ j, (c j).im • v j) = 0 := by
    have expand (j : ι) : c j • v j = (c j).re • v j + Complex.I • ((c j).im • v j) :=
      split_smul _ _
    simpa only [expand, Finset.sum_add_distrib, ← Finset.smul_sum] using hc
  have hi : Complex.I • (∑ j, (c j).im • v j) = -(∑ j, (c j).re • v j) := by
    exact eq_neg_of_add_eq_zero_right relation
  have iz := hU _ (member _) (hi ▸ U.neg_mem (member _))
  have rz : (∑ j, (c j).re • v j) = 0 := by simpa [iz] using relation
  exact Complex.ext (by simpa using ind _ rz i) (by simpa using ind _ iz i)


end RealComplexSubspace

namespace FacBridge

open OMA.S_mo_509079
open RealComplexSubspace

private lemma transport_indecomp {X Y : Type} [AddCommGroup X] [Module A X]
    [AddCommGroup Y] [Module A Y] (e : X ≃ₗ[A] Y) (h : IsIndecomposable A X) :
    IsIndecomposable A Y := by
  letI : Nontrivial X := h.1
  refine ⟨e.injective.nontrivial, ?_⟩
  intro P Q hPd hPq
  let orderEquiv := Submodule.orderIsoMapComap e
  have hc : IsCompl (orderEquiv.symm P) (orderEquiv.symm Q) :=
    orderEquiv.symm.isCompl_iff.mp ⟨hPd,codisjoint_iff.mpr hPq⟩
  rcases h.2 _ _ hc.disjoint hc.sup_eq_top with h0 | h0
  · exact Or.inl (by simpa using congrArg orderEquiv h0)
  · exact Or.inr (by simpa using congrArg orderEquiv h0)

private noncomputable def splitEquiv {X Y : Type} [AddCommGroup X] [Module A X]
    [AddCommGroup Y] [Module A Y] (h : IsIndecomposable A Y)
    (i : X →ₗ[A] Y) (r : Y →ₗ[A] X) (hr : Function.LeftInverse r i)
    (hnonzero : ∃ x : X, x ≠ 0) : Y ≃ₗ[A] X := by
  have hker : Disjoint i.range r.ker := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨x,rfl⟩ hx
    have hx' : r (i x) = 0 := hx
    rw [hr x] at hx'
    simp [hx']
  have htop : i.range ⊔ r.ker = ⊤ := by
    apply eq_top_iff.mpr
    intro y _
    exact Submodule.mem_sup.mpr ⟨i (r y), ⟨r y,rfl⟩, y - i (r y),
      by simp [LinearMap.mem_ker, hr (r y)], by abel⟩
  have hn : i.range ≠ ⊥ := by
    rintro hzero
    obtain ⟨x,hx⟩ := hnonzero
    have hi : i x ∈ i.range := ⟨x,rfl⟩
    rw [hzero, Submodule.mem_bot] at hi
    apply hx
    simpa [hr x, map_zero] using congrArg r hi
  exact (LinearEquiv.ofBijective i ⟨hr.injective,
    LinearMap.range_eq_top.mp (by simpa [(h.2 _ _ hker htop).resolve_left hn] using htop)⟩).symm

abbrev line {K E : Type} [Field K] [AddCommGroup E] [Module K E] (x : E) :=
  LinearMap.toSpanSingleton K E x

private lemma line_injective {K E : Type} [Field K] [AddCommGroup E] [Module K E]
    {x : E} (hx : x ≠ 0) : Function.Injective (line (K := K) x) := by
  intro a b h
  have h' : (a-b) • x = 0 := by simpa [sub_smul] using sub_eq_zero.mpr h
  exact sub_eq_zero.mp ((smul_eq_zero.mp h').resolve_right hx)

private lemma dual_line {K E : Type} [Field K] [AddCommGroup E] [Module K E]
    {x : E} (hx : x ≠ 0) (c : K) :
    (line (K := K) x).leftInverse (c • x) = c :=
  (line (K := K) x).leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (line_injective hx)) c

abbrev s₁ : ℝ →ₗ[ℝ] PUnit := 0
abbrev s₂ : PUnit →ₗ[ℝ] ℂ := 0
abbrev p₁ : ℝ →ₗ[ℝ] ℂ := Algebra.linearMap ℝ ℂ
abbrev m₁ : ℂ →ₗ[ℝ] ℂ := LinearMap.id

section Four

variable {V₀ W₀ : Type} [AddCommGroup V₀] [Module ℝ V₀]
  [AddCommGroup W₀] [Module ℂ W₀]
  (f : V₀ →ₗ[ℝ] W₀)

private noncomputable def split_source (h : IsIndecomposable A (Rep f))
    (v : V₀) (hv : v ≠ 0) (hfv : f v = 0) : Rep f ≃ₗ[A] Rep s₁ := by
  let i : Rep s₁ →ₗ[A] Rep f := hom s₁ f (line v) 0 (by intro x; simp [hfv])
  let r : Rep f →ₗ[A] Rep s₁ := hom f s₁ (line (K := ℝ) v).leftInverse 0 (by simp)
  apply splitEquiv h i r
  · intro x
    apply rep_ext
    · exact dual_line hv (src x)
    · exact Subsingleton.elim _ _
  · exact ⟨bundle s₁ 1 0, fun h => one_ne_zero (congrArg src h)⟩

private noncomputable def split_sink (h : IsIndecomposable A (Rep f))
    (w : W₀) (hw : w ≠ 0) (hz : ∀ v, f v = 0) : Rep f ≃ₗ[A] Rep s₂ := by
  let i : Rep s₂ →ₗ[A] Rep f := hom s₂ f 0 (line w) (by simp)
  let r : Rep f →ₗ[A] Rep s₂ := hom f s₂ 0 (line (K := ℂ) w).leftInverse (by simp [hz])
  apply splitEquiv h i r
  · intro x
    apply rep_ext
    · exact Subsingleton.elim _ _
    · exact dual_line hw (dst x)
  · exact ⟨bundle s₂ 0 1, fun h => one_ne_zero (congrArg dst h)⟩

private noncomputable def split_complex (h : IsIndecomposable A (Rep f))
    (hf : Function.Injective f) (w : W₀) (hw : w ≠ 0)
    (hline : ∀ c : ℂ, c • w ∈ f.range) : Rep f ≃ₗ[A] Rep m₁ := by
  let g : ℂ →ₗ[ℝ] V₀ :=
    f.leftInverse.comp ((line (K := ℂ) w).restrictScalars ℝ)
  have hg (c : ℂ) : f (g c) = c • w := by
    obtain ⟨v,hv⟩ := hline c
    change f (f.leftInverse (c • w)) = c • w
    rw [← hv, f.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hf)]
  let b : W₀ →ₗ[ℂ] ℂ := (line w).leftInverse
  let i : Rep m₁ →ₗ[A] Rep f := hom m₁ f g (line w) (fun c => (hg c).symm)
  let r : Rep f →ₗ[A] Rep m₁ := hom f m₁ ((b.restrictScalars ℝ).comp f) b (by simp)
  apply splitEquiv h i r
  · intro x
    apply rep_ext
    · change b (f (g (src x))) = src x
      rw [hg]
      exact dual_line hw _
    · exact dual_line hw (dst x)
  · exact ⟨bundle m₁ 1 0, fun h => one_ne_zero (congrArg src h)⟩

private noncomputable def split_scalar (h : IsIndecomposable A (Rep f))
    (v : V₀) (a : V₀ →ₗ[ℝ] ℝ) (b : W₀ →ₗ[ℂ] ℂ)
    (ha : a v = 1) (hab : ∀ x, b (f x) = (a x : ℂ)) : Rep f ≃ₗ[A] Rep p₁ := by
  let i : Rep p₁ →ₗ[A] Rep f := hom p₁ f (line v) (line (f v)) (by
    intro r
    change (r : ℂ) • f v = f (r • v)
    rw [Complex.coe_smul, map_smul])
  let r : Rep f →ₗ[A] Rep p₁ := hom f p₁ a b hab
  apply splitEquiv h i r
  · intro x
    apply rep_ext
    · change a (src x • v) = src x
      simp [ha]
    · change b (dst x • f v) = dst x
      simp [hab, ha]
  · exact ⟨bundle p₁ 1 0, fun h => one_ne_zero (congrArg src h)⟩



private lemma scalar_coefficient [FiniteDimensional ℝ V₀]
    (hfi : Function.Injective f) (hv : Nontrivial V₀)
    (hU : ∀ u ∈ f.range, Complex.I • u ∈ f.range → u = 0) :
    ∃ v : V₀, ∃ a : V₀ →ₗ[ℝ] ℝ, ∃ b : W₀ →ₗ[ℂ] ℂ,
      a v = 1 ∧ ∀ x, b (f x) = (a x : ℂ) := by
  classical
  let basis := Module.finBasis ℝ V₀
  let j : Fin (Module.finrank ℝ V₀) := ⟨0, Module.finrank_pos⟩
  let l : (Fin (Module.finrank ℝ V₀) → ℂ) →ₗ[ℂ] W₀ :=
    Fintype.linearCombination ℂ (f ∘ basis)
  have hli : LinearIndependent ℂ (f ∘ basis) :=
    independent_over_complex f.range hU _ (fun i => ⟨basis i,rfl⟩)
      (basis.linearIndependent.map' f (LinearMap.ker_eq_bot.mpr hfi))
  have hl : LinearMap.ker l = ⊥ :=
    LinearMap.ker_eq_bot.mpr (linearIndependent_iff_injective_fintypeLinearCombination.mp hli)
  let b : W₀ →ₗ[ℂ] ℂ := (LinearMap.proj j).comp l.leftInverse
  refine ⟨basis j, basis.coord j, b, by simp, ?_⟩
  have hbas (i : Fin (Module.finrank ℝ V₀)) :
      b (f (basis i)) = (basis.coord j (basis i) : ℂ) := by
    have heq : l (Pi.single i 1) = f (basis i) := by
      change Fintype.linearCombination ℂ (f ∘ basis) (Pi.single i 1) = _
      rw [Fintype.linearCombination_apply_single, one_smul]
      rfl
    change (l.leftInverse (f (basis i))) j = _
    rw [← heq, LinearMap.leftInverse_apply_of_inj hl]
    by_cases hi : i = j <;> simp [Pi.single_apply, Module.Basis.coord_apply, Finsupp.single_apply, eq_comm, hi]
  have hcomp : (b.restrictScalars ℝ).comp f =
      (Algebra.linearMap ℝ ℂ).comp (basis.coord j) := basis.ext hbas
  exact LinearMap.congr_fun hcomp

end Four

private structure PackedModule where
  carrier : Type
  [add : AddCommGroup carrier]
  [module : Module A carrier]
  [finite : Module.Finite A carrier]

private def pack (E : Type) [AddCommGroup E] [Module A E] [Module.Finite A E] : PackedModule :=
  ⟨E⟩

private def candidates : Fin 4 → PackedModule :=
  ![pack (Rep s₁), pack (Rep s₂), pack (Rep p₁), pack (Rep m₁)]

def canonical (i : Fin 4) : Type := (candidates i).carrier

instance canonicalGroup (i : Fin 4) : AddCommGroup (canonical i) := (candidates i).add

instance canonicalModule (i : Fin 4) : Module A (canonical i) := (candidates i).module

instance canonicalFinite (i : Fin 4) : Module.Finite A (canonical i) := (candidates i).finite

lemma classify [AddCommGroup V₀] [Module ℝ V₀] [FiniteDimensional ℝ V₀]
    [AddCommGroup W₀] [Module ℂ W₀] (f : V₀ →ₗ[ℝ] W₀)
    (h : IsIndecomposable A (Rep f)) : ∃ i : Fin 4, Nonempty (Rep f ≃ₗ[A] canonical i) := by
  classical
  by_cases hfi : Function.Injective f
  · by_cases hV : Nontrivial V₀
    · haveI : Nontrivial V₀ := hV
      by_cases hU : ∀ u ∈ f.range, Complex.I • u ∈ f.range → u = 0
      · obtain ⟨v,a,b,hav,hab⟩ := scalar_coefficient f hfi hV hU
        exact ⟨2, ⟨split_scalar f h v a b hav hab⟩⟩
      · push_neg at hU
        obtain ⟨w,hw1,hw2,hw⟩ := hU
        exact ⟨3, ⟨split_complex f h hfi w hw
          (fun c => ((complexPart f.range).smul_mem c ⟨hw1,hw2⟩).1)⟩⟩
    · letI : Subsingleton V₀ := not_nontrivial_iff_subsingleton.mp hV
      letI : Nontrivial (Rep f) := h.1
      obtain ⟨x,hx⟩ := exists_ne (0 : Rep f)
      have hs : dst x ≠ 0 := fun hz => hx (rep_ext (Subsingleton.elim _ _) hz)
      exact ⟨1, ⟨split_sink f h (dst x) hs (fun v => by rw [Subsingleton.elim v 0, map_zero])⟩⟩
  · simp only [Function.Injective, not_forall, Classical.not_imp] at hfi
    obtain ⟨x,y,hxy,hne⟩ := hfi
    exact ⟨0, ⟨split_source f h (x-y) (sub_ne_zero.mpr hne) (by rw [map_sub,hxy,sub_self])⟩⟩

theorem repFinite : IsRepFinite A := by
  refine ⟨4, canonical, canonicalGroup, canonicalModule, canonicalFinite, ?_⟩
  intro N _ _ _ h
  let eq := toRep N
  obtain ⟨i,⟨e⟩⟩ := classify (arrow N) (transport_indecomp eq h)
  exact ⟨i,⟨eq.trans e⟩⟩


end FacBridge

namespace FacBridge

open OMA.S_mo_509079

abbrev M := Rep m₁

private lemma sink_mem {P : Submodule A M} (hP : P ≠ ⊥) : bundle m₁ 0 1 ∈ P := by
  obtain ⟨x,hx,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
  obtain hs | hs := eq_or_ne (src x) 0
  · have hd : dst x ≠ 0 := fun hd => hn (rep_ext hs hd)
    convert P.smul_mem (diag 0 (dst x)⁻¹) hx using 1
    symm
    apply rep_ext
    · simp [diag]
    · simp [diag, inv_mul_cancel₀ hd, smul_eq_mul]
  · convert P.smul_mem (off (src x)⁻¹) hx using 1
    symm
    apply rep_ext
    · simp [off]
    · simp [off, inv_mul_cancel₀ hs, smul_eq_mul]

theorem indecomposableM : IsIndecomposable A M := by
  refine ⟨⟨bundle m₁ 1 0, 0, fun h => one_ne_zero (congrArg src h)⟩, ?_⟩
  intro P Q hD _
  by_contra! h
  exact one_ne_zero (congrArg dst (Submodule.disjoint_def.mp hD _ (sink_mem h.1) (sink_mem h.2)))

private def sourceCut (l : ℂ →ₗ[ℝ] ℝ) : Submodule A M :=
  componentSubmodule m₁ l.ker ⊤ (fun _ _ => Submodule.mem_top)

@[simp] private lemma mem_sourceCut (l : ℂ →ₗ[ℝ] ℝ) (x : M) :
    x ∈ sourceCut l ↔ l (src x) = 0 := by
  simp [sourceCut, LinearMap.mem_ker]

private lemma coatom_sourceCut (l : ℂ →ₗ[ℝ] ℝ) (v : ℂ) (hv : l v ≠ 0) :
    IsCoatom (sourceCut l) := by
  constructor
  · intro ht
    apply hv
    exact (mem_sourceCut l _).mp (show bundle m₁ v 0 ∈ sourceCut l by rw [ht]; trivial)
  · intro Q hQ
    obtain ⟨y,hy,hy'⟩ := SetLike.exists_of_lt hQ
    have hny : l (src y) ≠ 0 := fun h => hy' ((mem_sourceCut l y).mpr h)
    apply eq_top_iff.mpr
    intro x _
    let r := l (src x) / l (src y)
    have hxy : x - diag r 0 • y ∈ sourceCut l := by
      apply (mem_sourceCut l _).mpr
      change l (src x - src (diag r 0 • y)) = 0
      rw [map_sub, src_smul]
      change l (src x) - l (r • src y) = 0
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hny, sub_self]
    exact (sub_add_cancel x (diag r 0 • y)) ▸ Q.add_mem (hQ.le hxy) (Q.smul_mem _ hy)

theorem notLocalM : ¬ IsLocalModule A M := by
  rintro ⟨P,hP,huniq⟩
  have h₁ := coatom_sourceCut Complex.reLm 1 (by simp)
  have h₂ := coatom_sourceCut Complex.imLm Complex.I (by simp)
  have heq : sourceCut Complex.reLm = sourceCut Complex.imLm :=
    (huniq _ h₁).trans (huniq _ h₂).symm
  have hm : bundle m₁ Complex.I 0 ∈ sourceCut Complex.reLm := by simp
  rw [heq] at hm
  simpa using hm

private def scale (c : ℂ) : M →ₗ[A] M :=
  hom m₁ m₁ ((line (K := ℂ) c).restrictScalars ℝ) (line (K := ℂ) c) (by simp)

private lemma fac_of_nonzero_src {X : Type} [AddCommGroup X] [Module A X]
    (g : X →ₗ[A] M) (x : X) (hx : src (g x) ≠ 0) : InFac A X M := by
  let F : (Fin 2 → X) →ₗ[A] M :=
    g.comp (LinearMap.proj 0) + (scale Complex.I).comp (g.comp (LinearMap.proj 1))
  refine ⟨2, by decide, F, ?_⟩
  intro y
  let z := src y / src (g x)
  let w := dst y / src (g x)
  refine ⟨![diag z.re 0 • x + off w • x, diag z.im 0 • x], ?_⟩
  simp only [F, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.proj_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, map_add, map_smul]
  apply rep_ext
  · simp only [src_add, scale, hom, LinearMap.coe_mk, AddHom.coe_mk, src_bundle, src_smul, diag,
      off, TrivSqZeroExt.fst_inl, TrivSqZeroExt.fst_inr, Prod.fst_zero, zero_smul, add_zero,
      LinearMap.coe_restrictScalars, LinearMap.toSpanSingleton_apply, smul_eq_mul]
    simp only [← Complex.coe_smul, smul_eq_mul]
    calc
      _ = ((z.re:ℂ) + (z.im:ℂ) * Complex.I) * src (g x) := by ring
      _ = src y := by rw [Complex.re_add_im]; exact div_mul_cancel₀ _ hx
  · simp only [dst_add, scale, hom, LinearMap.coe_mk, AddHom.coe_mk, dst_bundle, dst_smul, diag,
      off, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_inr,
      Prod.snd_zero, zero_smul, add_zero, zero_add, LinearMap.toSpanSingleton_apply, smul_eq_mul,
      zero_mul, LinearMap.id_apply]
    exact div_mul_cancel₀ _ hx

theorem facPrimeM : IsFacPrime A M := by
  classical
  intro X₁ _ _ X₂ _ _ hfac
  obtain ⟨n,_,F,hF⟩ := hfac
  by_contra! h
  have h₁ (i : Fin n) (x : X₁) : src (F (Pi.single i (x, (0 : X₂)))) = 0 := by
    let g : X₁ →ₗ[A] M := F.comp ((LinearMap.single A (fun _ : Fin n => X₁ × X₂) i).comp
      (LinearMap.inl A X₁ X₂))
    by_contra hx
    exact h.1 (fac_of_nonzero_src g x hx)
  have h₂ (i : Fin n) (x : X₂) : src (F (Pi.single i ((0 : X₁), x))) = 0 := by
    let g : X₂ →ₗ[A] M := F.comp ((LinearMap.single A (fun _ : Fin n => X₁ × X₂) i).comp
      (LinearMap.inr A X₁ X₂))
    by_contra hx
    exact h.2 (fac_of_nonzero_src g x hx)
  obtain ⟨y,hy⟩ := hF (bundle m₁ 1 0)
  have hy' : y = ∑ i : Fin n, (Pi.single i ((y i).1, (0 : X₂)) + Pi.single i ((0 : X₁), (y i).2)) := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Pi.single_eq_of_ne (Ne.symm hi)]
    · simp
  have hz : src (F y) = 0 := by
    rw [hy', map_sum]
    simp only [map_add]
    have sum_src (G : Fin n → M) : src (∑ i, G i) = ∑ i, src (G i) := by
      exact map_sum
        ({ toFun := src, map_zero' := rfl, map_add' := fun _ _ => rfl } : M →+ ℂ) _ _
    simp [sum_src, h₁, h₂]
  rw [hy] at hz
  exact one_ne_zero hz

end FacBridge

open FacBridge in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_509079.main) := by
  intro h
  exact notLocalM (h ℝ A repFinite M indecomposableM facPrimeM)
