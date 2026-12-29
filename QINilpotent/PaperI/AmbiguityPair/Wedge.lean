module

public import QINilpotent.PaperI.AmbiguityPair.Growth

/-! Contraction of a decomposable alternating form against two Hilbert-valued fields. -/
@[expose] public section
namespace QINilpotent.PaperI.Ambiguity
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak Mark Scaling
open scoped RealInnerProductSpace ENNReal Pointwise

variable {E U W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    [AddCommGroup W] [Module ℝ W]

theorem wedge (β : U →ₗ[ℝ] U →ₗ[ℝ] W) (f : Dual ℝ W) (x y : Dual ℝ U)
    (value : ∀ a b, f (β a b) = x a * y b - x b * y a) (p q : Values U E) :
    f (pair β p q) = ⟪p x,q y⟫ - ⟪p y,q x⟫ := by
  induction p using Mark.induction with
  | zero => simp
  | add p p' hp hp' =>
    simp only [map_add,LinearMap.add_apply,inner_add_left,hp,hp']
    abel
  | pure u t =>
    induction q using Mark.induction with
    | zero => simp
    | add q q' hq hq' =>
      simp only [map_add,LinearMap.add_apply,inner_add_right,hq,hq']
      abel
    | pure v s =>
      rw [on_simple,map_smul,value]
      simp only [simple_apply,real_inner_smul_left,real_inner_smul_right,smul_eq_mul]
      ring

end QINilpotent.PaperI.Ambiguity
