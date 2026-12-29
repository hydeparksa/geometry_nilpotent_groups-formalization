module

public import QINilpotent.PaperI.HessianRows.Increment
public import QINilpotent.PaperI.MotionLog.Inner

/-! The comparison log at a single point and its continuation across a fresh segment. -/
@[expose] public section
namespace QINilpotent.PaperI.Powers
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open LieSubmodule

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ}
    {D : CentralFiltration d m} (Q : Split D) (A : M →ₗ[ℝ] M)

def comparison (d : ExpChart H M) (A : M →ₗ[ℝ] M) (a b : M) : M :=
  d.product (d.product (-a,b),-A (b-a))

omit [FiniteDimensional ℝ M] [IsTopologicalGroup H] in
theorem comparison_exp (a b : M) : d.exp (comparison d A a b) =
    (d.exp a)⁻¹ * d.exp b * (d.exp (A (b-a)))⁻¹ := by
  simp only [comparison,ExpChart.product,d.neg,d.exp.apply_symm_apply]

omit [FiniteDimensional ℝ M] [IsTopologicalGroup H] in
theorem comparison_step {a b Y Z : M}
    (add : A (d.product (b,Z) - d.product (a,Y)) = A (b-a) + A (Z-Y)) :
    comparison d A (d.product (a,Y)) (d.product (b,Z)) =
      step d (comparison d A a b) (A (b-a)) Y Z (A (Z-Y)) := by
  apply d.exp.injective
  simp only [step,d.exp.apply_symm_apply,comparison_exp,add,d.neg,
    show ∀ x y, d.exp (d.product (x,y)) = d.exp x * d.exp y from
      fun x y => d.exp.apply_symm_apply _]
  group

include Q in
theorem comparison_poly : PolynomialMap (fun x : M × M => comparison d A x.1 x.2) := by
  have p := Cocycle.product_poly Q
  have a := PolynomialMap.linear (LinearMap.fst ℝ M M)
  have b := PolynomialMap.linear (LinearMap.snd ℝ M M)
  exact p.comp ((p.comp (a.neg.pair b)).pair ((b.sub a).map A).neg)

end QINilpotent.PaperI.Powers
