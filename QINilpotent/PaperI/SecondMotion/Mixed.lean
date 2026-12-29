module

public import QINilpotent.PaperI.SecondMotion.Law

/-! The mixed term is a cocycle in the first variable and additive in the second. -/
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

omit [IsProbabilityMeasure μ] in
theorem lower_ae (g : ℝ → G) (r : ℝ) : ⇑(m.lower g r) =ᵐ[μ] m.k (g r) :=
  fieldVector_ae _

theorem mixed_ae (g j : ℝ → G) (r : ℝ) :
    ⇑(m.mixed g j r) =ᵐ[μ] m.cross (g r) (j r) := fieldVector_ae _

include hg hj in
theorem mixed_left (k : ℝ → G) :
    m.mixed (g*j) k = m.mixed g k + translate S g (m.mixed j k) := by
  funext r
  apply Lp.ext
  filter_upwards [m.mixed_ae (g*j) k r,m.mixed_ae g k r,
    (T.mp (g r)).quasiMeasurePreserving.ae_eq_comp (m.mixed_ae j k r),
    T.apply (g r) (m.mixed j k r),Lp.coeFn_add (m.mixed g k r) (S.T (g r) (m.mixed j k r)),
    m.first (hg r) (hj r)] with ω a b c e f u
  rw [Pi.add_apply,translate_apply,a,f,Pi.add_apply,e,c,b]
  simp only [Function.comp_apply,cross,Pi.mul_apply,u,m.mark (hg r) (hj r),smul_add,
    map_add,LinearMap.add_apply]
  abel

include hj hk in
theorem mixed_right (g : ℝ → G) : m.mixed g (j*k) = m.mixed g j + m.mixed g k := by
  funext r
  apply Lp.ext
  filter_upwards [m.mixed_ae g (j*k) r,m.mixed_ae g j r,m.mixed_ae g k r,
    Lp.coeFn_add (m.mixed g j r) (m.mixed g k r)] with ω a b c e
  rw [Pi.add_apply,a,e,Pi.add_apply,b,c]
  simp only [cross,Pi.mul_apply,m.mark (hj r) (hk r),map_add]

end Motion

end QINilpotent.PaperI.Scaling
