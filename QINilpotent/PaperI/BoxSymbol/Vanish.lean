module

public import QINilpotent.PaperI.BoxSymbol.Common

/-! The chosen complement removes the common kernel, and any non-zero frequency then determines the remaining variables. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII PaperII.Weak PaperII.FiniteType Filter Topology MeasureTheory Measure

variable {V Z ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup Z] [Module ℝ Z] {τ : Triple V Z} (f : Flag.Frame τ ι)
    [FiniteDimensional ℝ V] [FiniteDimensional ℝ Z]
variable {f} {F : Components V Z ℂ} {ξ : V →ₗ[ℝ] ℂ}
namespace BoxSystem
variable (h : BoxSystem f F (scalars ξ))
include h

theorem first_zero : F.u = 0 := by
  apply LinearMap.ext
  intro p
  have he := h.projected p
  rw [map_sub,sub_eq_zero] at he
  rw [he,LinearMap.zero_apply]
  apply (evalEquiv ℝ ℂ).injective
  refine LinearMap.ext fun l => ?_
  change l (F.u _) = l 0
  rw [← Cones.sample_apply,LinearMap.comp_apply,clean_zero f (h.sample_common l),map_zero,map_zero]

theorem vanish (ne : ξ ≠ 0) : F.u = 0 ∧ F.w = 0 ∧ F.z = 0 := by
  obtain ⟨v,hv⟩ : ∃ v, ξ v ≠ 0 := by
    by_contra! a
    exact ne (LinearMap.ext a)
  have w : F.w = 0 := by
    refine LinearMap.ext fun a => LinearMap.ext fun p => ?_
    have g := h.contact.1 a v p
    rw [h.first_zero,LinearMap.zero_apply,add_zero] at g
    exact (mul_eq_zero.mp (show ξ v * F.w a p = 0 from g)).resolve_left hv
  refine ⟨h.first_zero,w,LinearMap.ext fun p => ?_⟩
  have g := h.contact.2 v p
  rw [w,LinearMap.zero_apply,LinearMap.zero_apply,add_zero] at g
  exact (mul_eq_zero.mp (show ξ v * F.z p = 0 from g)).resolve_left hv

end BoxSystem

end QINilpotent.PaperI.Geometry
