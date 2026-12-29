module

public import QINilpotent.Common.LocalCover.Cover
public import Mathlib.Topology.Homotopy.Lifting

/-! The identity on the simply connected group lifts through the covering, and uniqueness of lifts makes this section a two-sided inverse. -/
@[expose] public section
namespace QINilpotent.LocalCover
open Module Set Filter Topology Metric
open Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SimplyConnectedSpace G] [LocallyPathConnectedSpace G]
    {F : E → G} {R : E → E → E}
    (zero : F 0 = 1) (neg : ∀ x, F (-x) = (F x)⁻¹) (loc : IsLocalHomeomorph F)
    (cont : Continuous (Function.uncurry R)) (unit : ∀ x, R x 0 = x)
    (mul : ∀ x y, F (R x y) = F x * F y)

include zero neg loc cont unit mul in
theorem bijective : Function.Bijective F := by
  have cov := covering zero neg loc cont unit mul
  obtain ⟨s,hs,eq⟩ := (cov.existsUnique_continuousMap_lifts (ContinuousMap.id G) 1 0 zero).exists
  have right : Function.RightInverse s F := fun g => congrFun eq g
  have t : s ∘ F = id := by
    refine cov.eq_of_comp_eq (s.continuous.comp loc.continuous) continuous_id ?_ 0 ?_
    · exact funext fun x => right (F x)
    · exact (congrArg s zero).trans hs
  have left : Function.LeftInverse s F := fun x => congrFun t x
  exact ⟨left.injective,right.surjective⟩

end QINilpotent.LocalCover
