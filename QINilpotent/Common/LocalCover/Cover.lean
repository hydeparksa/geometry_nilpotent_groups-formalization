module

public import QINilpotent.Common.LocalCover.Sheet

/-! Local homeomorphisms from a vector space lifting multiplication and inversion are coverings. Applying the same displacement section above each group element also covers a possibly empty fibre. -/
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

include zero neg loc cont unit mul in
theorem covering : IsCoveringMap F := by
  intro g
  obtain ⟨e,he,hF⟩ := loc 0
  let U := (fun z => g⁻¹ * z) ⁻¹' e.target
  have hg : g ∈ U := by
    change g⁻¹ * g ∈ e.target
    rw [inv_mul_cancel,← zero,hF]
    exact e.map_source he
  have hu : IsOpen U := e.open_target.preimage (continuous_const.mul continuous_id)
  let s : U → E := fun y => e.symm (g⁻¹ * y.val)
  have hs : Continuous s := e.continuousOn_symm.comp_continuous
    (continuous_const.mul continuous_subtypeVal) (fun z => z.property)
  have sec (z : U) : F (s z) = g⁻¹ * z.val := by
    rw [hF]
    exact e.right_inv z.property
  exact ⟨discrete loc g,U,hg,hu,hu.preimage loc.continuous,
    sheet neg loc cont unit mul g s hs sec⟩

end QINilpotent.LocalCover
