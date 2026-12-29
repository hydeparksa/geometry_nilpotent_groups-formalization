module

public import QINilpotent.PaperI.SecondMotion.Closure

/-! The mixed term has the critical power and the area has strictly smaller power. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G U : Type*} [Group G] [AddCommGroup U] [Module ℝ U]
    {S : Action G (Hilbert μ)} {T : Spatial S} {D : Subgroup G} {B : U →ₗ[ℝ] Dual ℝ U}
namespace Motion
variable (m : Motion T D B) {g j k : ℝ → G}
    (hg : ∀ r, g r ∈ D) (hj : ∀ r, j r ∈ D) (hk : ∀ r, k r ∈ D)
variable (w : TwoScales B)
variable {m w} (u : m.Controlled w g) (v : m.Controlled w j)
variable [FiniteDimensional ℝ U]
omit [IsProbabilityMeasure μ]
include u v

theorem Controlled.cross :
    FieldCost μ w.height (fun r => m.cross (g r) (j r)) := by
  have kill : ∀ u ∈ w.M ⊔ w.A, ∀ v ∈ w.A, B u v = 0 := by
    intro x hx y hy
    obtain ⟨p,hp,q,hq,rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add,LinearMap.add_apply,w.on_A _ hp _ hy,w.isotropic _ hq _ hy,zero_add]
  exact mixed_estimate B kill (u.raw.add (u.mark.scale (1/2))) v.mark
    ((u.off.mono le_sup_left).add ((u.short.mono le_sup_right).scale (1/2)))
    v.short le_rfl (add_comm _ _).le

theorem Controlled.area :
    FieldCost μ w.lower (fun r ω =>
      (1/2 : ℝ) * B (m.f (g r) ω) (m.f (j r) (T.shift (g r) ω))) := by
  have hs := fun r => T.mp (g r)
  exact (area_estimate B w.on_N w.le m.skew u.raw (v.raw.shift hs)
    u.off (v.off.shift hs) u.low (v.low.shift hs) (le_max_left _ _) (le_max_right _ _)).scale _

end Motion

end QINilpotent.PaperI.Scaling
