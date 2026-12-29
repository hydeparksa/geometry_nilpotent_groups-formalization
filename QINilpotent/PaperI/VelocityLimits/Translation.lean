module

public import QINilpotent.PaperI.VelocityLimits.Orbit

/-! Strong derivatives of spatial translations hold in every finite moment. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : Type*} [Group G] [TopologicalSpace G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {S : Action G (Hilbert μ)} {a : L} {x y : Hilbert μ}
    (T : Spatial S) (strong : S.Strong)
variable [IsProbabilityMeasure μ]

include strong

theorem Spatial.scalar_rate (h : S.HasD e a x y) (hx : All x) (hy : All y)
    {b v : Ω → ℝ} (hb : ⇑x =ᵐ[μ] b) (hv : ⇑y =ᵐ[μ] v) :
    Rate μ (fun t ω => b (T.shift (e.exp (t • a)) ω)) b v := by
  refine Rate.of_strong (x := fun t => S.T (e.exp (t • a)) x) h (fun t =>
    (T.apply _ x).trans ((T.mp _).quasiMeasurePreserving.ae_eq_comp hb)) ?_ hv ?_ hy ?_
  · simpa only [zero_smul,e.zero,S.one] using hb
  · simpa only [zero_smul,e.zero,S.one] using hx
  · intro t ht p hp hu
    rw [zero_smul,e.zero,S.one]
    have hh := T.orbit_bound strong h hy t ht p hp hu
    exact ⟨level_finite hh,level_le hh (positive _ _)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {b v : Values E (Hilbert μ)}

theorem Spatial.rate (h : ∀ l, S.HasD e a (b l) (v l)) (hb : HasMoments μ (rep b))
    (hv : HasMoments μ (rep v)) :
    Rate μ (fun t ω => rep b (T.shift (e.exp (t • a)) ω)) (rep b) (rep v) := by
  apply Rate.coordinates
  · rw [zero_smul,e.zero]
    apply Realises.unique (p := b) _ (rep_real b)
    intro l
    have hh := T.apply 1 (b l)
    rw [S.one] at hh
    exact hh.trans ((T.mp _).quasiMeasurePreserving.ae_eq_comp (rep_real b l))
  · intro l
    exact T.scalar_rate strong (h l) ((hb.linear l).congr (rep_real b l).symm)
      ((hv.linear l).congr (rep_real v l).symm) (rep_real b l) (rep_real v l)

end QINilpotent.PaperI.Scaling
