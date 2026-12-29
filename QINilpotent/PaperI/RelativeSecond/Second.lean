module

public import QINilpotent.PaperI.RelativeSecond.Adjoint

/-! For a relative gauge in the ideal, the second component sees the sum of the old and new first errors. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open Geometry

variable {H M : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {d : ExpChart H M} {m : ℕ} (D : CentralFiltration d m)
    {N : Submodule ℝ M} (hN : d.ideal N)
    {W : Type*} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (p : M →ₗ[ℝ] W)
namespace Cocycle
include D
variable {x a b u v : M} (kill : ∀ x ∈ N, ∀ z ∈ derived d N, p (d.ad x z) = 0)
include hN kill

theorem compare_second (hx : x ∈ N) (ha : b-a ∈ N) (hm : v-u ∈ derived d N) :
    let w := d.ad x a + d.psi x (b-a)
    (2:ℝ) • p (w + d.ad u x - (b-a)) = p (d.ad x ((a-u)+(b-v))) := by
  intro w
  have eq : (a-u)+(b-v) = (a-u) + (a-u) + (b-a) - (v-u) := by abel
  conv_rhs => rw [eq,map_sub (d.ad x),map_sub p,kill x hx _ hm,sub_zero]
  dsimp only [w]
  conv_lhs => rw [ExpChart.ad_skew D.smooth u x,map_sub p,map_add p,map_add p,map_neg p,
    psi_two D hN p kill hx ha]
  conv_rhs => rw [map_add (d.ad x),map_add (d.ad x),map_sub (d.ad x) a,
    map_add p,map_add p,map_sub p (d.ad x a)]
  module

end Cocycle

end QINilpotent.PaperI.Scaling
