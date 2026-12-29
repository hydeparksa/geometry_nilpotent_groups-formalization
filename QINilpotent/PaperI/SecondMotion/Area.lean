module

public import QINilpotent.PaperI.SecondMotion.Mixed

/-! The only error in the second law is the product of two first errors. -/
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

include hg hj in
theorem area_ae (r : ℝ) :
    ⇑((m.lower (g*j) - (m.lower g + translate S g (m.lower j) + m.mixed g j)) r) =ᵐ[μ]
      fun ω => (1/2 : ℝ) * B (m.f (g r) ω) (m.f (j r) (T.shift (g r) ω)) := by
  let u := m.lower g r
  let v := S.T (g r) (m.lower j r)
  let w := m.mixed g j r
  filter_upwards [Lp.coeFn_sub (m.lower (g*j) r) (u+v+w),
    Lp.coeFn_add (u+v) w,Lp.coeFn_add u v,m.lower_ae (g*j) r,m.lower_ae g r,
    T.apply (g r) (m.lower j r),(T.mp (g r)).quasiMeasurePreserving.ae_eq_comp (m.lower_ae j r),
    m.mixed_ae g j r,m.second (hg r) (hj r)] with ω a b c e f j₁ j₂ k s
  change (m.lower (g*j) r - (u+v+w)) ω = _
  rw [a,Pi.sub_apply,b,Pi.add_apply,c,Pi.add_apply,e]
  unfold u v w
  rw [f,j₁,j₂,k]
  simp only [Function.comp_apply,cross,Pi.mul_apply,s,add_sub_cancel_left]

end Motion

end QINilpotent.PaperI.Scaling
