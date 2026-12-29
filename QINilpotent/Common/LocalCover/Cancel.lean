module

public import Mathlib.Topology.Covering.Basic
public import Mathlib.Analysis.Normed.Module.Convex

/-! Cancellation for a continuous lift of multiplication follows by uniqueness of lifts on the connected vector space. -/
@[expose] public section
namespace QINilpotent.LocalCover
open Module Set Filter Topology Metric
open Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {F : E → G} {R : E → E → E}
    (zero : F 0 = 1) (neg : ∀ x, F (-x) = (F x)⁻¹) (loc : IsLocalHomeomorph F)
    (cont : Continuous (Function.uncurry R)) (unit : ∀ x, R x 0 = x)
    (mul : ∀ x y, F (R x y) = F x * F y)

omit [IsTopologicalGroup G] in
include neg loc cont unit mul in
theorem cancel (x y : E) : R (R x y) (-y) = x := by
  have hc : Continuous (fun t => R (R x t) (-t)) :=
    cont.comp ((cont.comp (continuous_const.prodMk continuous_id)).prodMk continuous_neg)
  have he (t : E) : F (R (R x t) (-t)) = F x := by
    rw [mul,mul,neg,mul_inv_cancel_right]
  have h := (T2Space.isSeparatedMap F).const_of_comp loc.isLocallyInjective hc
    (fun t s => (he t).trans (he s).symm) y 0
  simpa only [neg_zero,unit] using h

omit [IsTopologicalGroup G] [Group G] [NormedSpace ℝ E] in
include loc in
theorem discrete (g : G) : DiscreteTopology (F ⁻¹' {g}) :=
  (loc.isLocalHomeomorphOn.isDiscrete_of_image
    (subsingleton_singleton.isDiscrete.mono (Set.image_preimage_subset _ _))).to_subtype

end QINilpotent.LocalCover
