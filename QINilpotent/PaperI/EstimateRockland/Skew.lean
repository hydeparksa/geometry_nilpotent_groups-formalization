module

public import QINilpotent.PaperI.EstimateOperator.Grade

/-! The algebra shared by integration by parts on compact tests and
differentiation of a unitary representation. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Module


namespace Operator
open FreeAlgebra (lift lift_ι_apply)
variable {M ι : Type*} [AddCommGroup M] [Module ℝ M]
    {B : M →ₗ[ℝ] M →ₗ[ℝ] ℝ} {X : ι → End ℝ M}

/-- A symmetric nonnegative pairing for which the letters are skew. -/
structure Skew (B : M →ₗ[ℝ] M →ₗ[ℝ] ℝ) (X : ι → End ℝ M) : Prop where
  symm : ∀ x y, B x y = B y x
  pos : ∀ x, 0 ≤ B x x
  anti : ∀ i x y, B (X i x) y = -B x (X i y)

namespace Skew
variable (h : Skew B X)
include h

theorem diagonal (i : ι) (x : M) : B (X i x) x = 0 := by
  have t := h.anti i x x
  rw [h.symm x] at t
  exact eq_zero_of_neg_eq t.symm

theorem adjoint (P : Operator ι) (x y : M) :
    B (lift ℝ X P x) y = B x (lift ℝ X (adj P) y) := by
  induction P using FreeAlgebra.induction generalizing x y with
  | grade0 t =>
    rw [adj_constant,AlgHom.commutes,Algebra.algebraMap_eq_smul_one,LinearMap.smul_apply,
      LinearMap.smul_apply,map_smul,LinearMap.smul_apply,map_smul]
    rfl
  | grade1 i =>
    rw [adj_letter,map_neg,LinearMap.neg_apply,map_neg,lift_ι_apply]
    exact h.anti _ _ _
  | mul P Q ih jh =>
    rw [adj_mul,map_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp,ih,jh]
  | add P Q ih jh =>
    rw [map_add,map_add,map_add,LinearMap.add_apply,LinearMap.add_apply,
      map_add,LinearMap.add_apply,map_add,ih,jh]

theorem pairing (P : Operator ι) (x y : M) :
    B (lift ℝ X (adj P * P) x) y = B (lift ℝ X P x) (lift ℝ X P y) := by
  rw [map_mul,mul_apply_eq_comp,h.adjoint (adj P),adj_adj]

end Skew
end Operator

end QINilpotent.PaperI.Estimates
