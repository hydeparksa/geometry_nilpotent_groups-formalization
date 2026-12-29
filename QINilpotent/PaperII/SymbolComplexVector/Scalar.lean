module

public import QINilpotent.PaperII.SymbolTestRigidity.Theorem
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-! Complexification of finite-dimensional chains, including the underlying additive monoids. -/
@[expose] public section
namespace QINilpotent.PaperII
open Set Module Filter Topology


namespace SymbolComplex
open SymbolTest
open scoped TensorProduct

variable {E F J : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid F] [Module ℝ F]
    [AddCommMonoid J] [Module ℝ J]
    {M : Type*} [AddCommGroup M] [Module ℂ M] [Module ℝ M] [IsScalarTower ℝ ℂ M]

noncomputable abbrev Vec (E : Type*) [AddCommMonoid E] [Module ℝ E] := ℂ ⊗[ℝ] E

noncomputable def inc : E →ₗ[ℝ] Vec E := TensorProduct.mk ℝ ℂ E 1

noncomputable def leftPart (f : ℂ →ₗ[ℝ] ℝ) : Vec E →ₗ[ℝ] E :=
  TensorProduct.lift (LinearMap.mk₂ ℝ (fun z x => f z • x)
    (by intros; rw [map_add,add_smul]) (by intros; rw [map_smul,smul_assoc])
    (by intros; rw [smul_add]) (by intros; rw [smul_comm]))

noncomputable abbrev re : Vec E →ₗ[ℝ] E := leftPart Complex.reLm
noncomputable abbrev im : Vec E →ₗ[ℝ] E := leftPart Complex.imLm

theorem re_inc (x : E) : re (inc x) = x := one_smul ℝ x
theorem im_inc (x : E) : im (inc x) = 0 := zero_smul ℝ x

theorem inc_injective : Function.Injective (inc (E := E)) :=
  Function.LeftInverse.injective (g := re) re_inc

theorem scaled_inc (z : ℂ) (x : E) : z • inc x = z ⊗ₜ[ℝ] x := by
  change z • ((1:ℂ) ⊗ₜ[ℝ] x) = _
  rw [TensorProduct.smul_tmul',smul_eq_mul,mul_one]

theorem re_smul (z : ℂ) (x : E) : re (z • inc x) = z.re • x := by rw [scaled_inc]; rfl

theorem im_smul (z : ℂ) (x : E) : im (z • inc x) = z.im • x := by rw [scaled_inc]; rfl

theorem vec_induction {motive : Vec E → Prop} (x : Vec E) (real : ∀ a, motive (inc a))
    (add : ∀ a b, motive a → motive b → motive (a+b))
    (mul : ∀ (r : ℂ) a, motive a → motive (r • a)) : motive x := by
  induction x using TensorProduct.inductionOn with
  | tmul t a => rw [← scaled_inc]; exact mul t _ (real a)
  | add a b t u => exact add _ _ t u

theorem cast_smul {W : Type*} [AddCommMonoid W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]
    (r : ℝ) (x : W) : r • x = (r : ℂ) • x := (algebraMap_smul ℂ r x).symm

theorem expansion (x : Vec E) : inc (re x) + Complex.I • inc (im x) = x := by
  induction x using TensorProduct.inductionOn with
  | tmul z a =>
    rw [← scaled_inc,re_smul,im_smul,map_smul,map_smul,
      cast_smul z.re,cast_smul z.im,smul_smul,← add_smul,mul_comm Complex.I,
      Complex.re_add_im]
  | add a b t u =>
    rw [map_add,map_add,map_add,map_add,smul_add,add_add_add_comm,t,u]

theorem coordinates {x y : Vec E} (h : re x = re y) (k : im x = im y) : x = y := by
  rw [← expansion x,h,k,expansion]

noncomputable abbrev base (f : E →ₗ[ℝ] F) : Vec E →ₗ[ℂ] Vec F := f.baseChange ℂ

noncomputable abbrev extC (f : E →ₗ[ℝ] M) : Vec E →ₗ[ℂ] M := f.liftBaseChange ℂ

theorem base_inc (f : E →ₗ[ℝ] F) (x : E) : base f (inc x) = inc (f x) := rfl
theorem extC_inc (f : E →ₗ[ℝ] M) (x : E) : extC f (inc x) = f x := one_smul _ _

theorem re_base (f : E →ₗ[ℝ] F) (x : Vec E) : re (base f x) = f (re x) := by
  induction x using TensorProduct.inductionOn with
  | tmul t a => rw [← scaled_inc,map_smul,base_inc,re_smul,re_smul,map_smul]
  | add a b t u => rw [map_add,map_add,map_add,map_add,t,u]

theorem im_base (f : E →ₗ[ℝ] F) (x : Vec E) : im (base f x) = f (im x) := by
  induction x using TensorProduct.inductionOn with
  | tmul t a => rw [← scaled_inc,map_smul,base_inc,im_smul,im_smul,map_smul]
  | add a b t u => rw [map_add,map_add,map_add,map_add,t,u]

end SymbolComplex

end QINilpotent.PaperII
