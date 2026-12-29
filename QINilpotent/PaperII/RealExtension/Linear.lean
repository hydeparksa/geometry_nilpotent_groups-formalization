module

public import QINilpotent.PaperII.RealExtension.Derivation

/-! The complex-linear part determined by a real-part projection. This will extend the given map on the real generators. -/
@[expose] public section
namespace QINilpotent.PaperII.RealLayers
open Module Set LieAlgebra
open Serre PeriodicModel
open scoped TensorProduct

variable {N W : Type*} [AddCommGroup N] [Module ℂ N] [Module ℝ N] [IsScalarTower ℝ ℂ N]
    [AddCommGroup W] [Module ℂ W] [Module ℝ W] [IsScalarTower ℝ ℂ W]

theorem linear_of_imaginary (f : N →ₗ[ℝ] W)
    (h : ∀ x, f (Complex.I • x) = Complex.I • f x) (t : ℂ) (x : N) : f (t • x) = t • f x := by
  rw [← Complex.re_add_im t,add_smul,mul_smul,add_smul,mul_smul,
    show (t.re:ℂ) = algebraMap ℝ ℂ t.re from rfl,show (t.im:ℂ) = algebraMap ℝ ℂ t.im from rfl,
    algebraMap_smul,algebraMap_smul,algebraMap_smul,algebraMap_smul,map_add,map_smul,map_smul,h]
  
noncomputable def complexPart (f : N →ₗ[ℝ] W) : N →ₗ[ℂ] W :=
  let g : N →ₗ[ℝ] W :=
    { toFun := fun x => f x - Complex.I • f (Complex.I • x)
      map_add' x y := by rw [map_add,smul_add,map_add,smul_add,add_sub_add_comm]
      map_smul' t x := by
        rw [map_smul,smul_comm Complex.I t,map_smul,smul_comm Complex.I t,
          RingHom.id_apply,smul_sub] }
  { toFun := g
    map_add' := map_add g
    map_smul' := linear_of_imaginary g (by
      intro x
      change f (Complex.I • x) - Complex.I • f (Complex.I • Complex.I • x) =
        Complex.I • (f x - Complex.I • f (Complex.I • x))
      rw [smul_smul,Complex.I_mul_I,neg_one_smul,map_neg,smul_neg,sub_neg_eq_add,smul_sub,
        smul_smul,Complex.I_mul_I,neg_one_smul,sub_neg_eq_add,add_comm]) }

theorem complexPart_apply (f : N →ₗ[ℝ] W) (x : N) :
    complexPart f x = f x - Complex.I • f (Complex.I • x) := rfl

end QINilpotent.PaperII.RealLayers
