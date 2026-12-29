module

public import QINilpotent.PaperI.LoopQuadratic.Pair

/-! Bilinear rebase terms with fresh second factor satisfy the same step estimate. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {Ω G : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] {B : Set G} {u v : G → G → Ω → ℝ}
variable [TopologicalSpace G] (O : Origins μ G)
    {U V : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    {x : G → Ω → U} {y : G → Ω → V}
    (hB : IsCompact B) (hy : OnCompacts μ y) (l : Dual ℝ V)
    (hx : OnCompacts μ x)
    (add : ∀ a b, x (a*b) =ᵐ[μ] fun ω => x a ω + x b (O.move a ω)) (r : Dual ℝ U)
    [FiniteDimensional ℝ U]
    (small : ∀ l : Dual ℝ U, Small B (fun g => lpNorm (fun ω => l (x g ω)) (2*2) μ))

include hB hy hx add small in
theorem StepCost.bilinear (A : U →ₗ[ℝ] Dual ℝ V) :
    StepCost μ B (fun g h ω => A (x g ω) (y h (O.move g ω))) := by
  let e := Module.finBasis ℝ U
  have he (u : U) (v : V) : A u v = ∑ j, e.coord j u * A (e j) v := by
    conv => lhs; rw [← e.sum_repr u]
    simp only [_root_.map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul]
    rfl
  conv => arg 3; ext g h ω; rw [he]
  refine StepCost.sum _ (x := fun j g h ω => e.coord j (x g ω) * A (e j) (y h (O.move g ω))) ?_
  exact fun j _ => StepCost.pair O hB hy (A (e j)) hx add (e.coord j) (small _)

end QINilpotent.PaperI.Loops
