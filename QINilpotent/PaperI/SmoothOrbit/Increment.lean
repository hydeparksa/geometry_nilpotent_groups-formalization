module

public import QINilpotent.PaperI.SmoothOrbit.Graph

/-! Integrate the velocity in the fourth moment space and compare with its scalar primitive. -/
@[expose] public section
namespace QINilpotent.PaperI.Window
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ContDiff

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {S : Action G (Hilbert μ)} {R : FourthAction S}
    {a : L} {u v : Fourth μ}
variable {α : L →ₗ[ℝ] Fourth μ}

noncomputable def lower (α : L →ₗ[ℝ] Fourth μ) := embed.toLinearMap.comp α

noncomputable def arc (R : FourthAction S) (e : ExpChart G L) (α : L →ₗ[ℝ] Fourth μ)
    (x : L) (t : ℝ) := R.T (e.exp (t • x)) (α x)

noncomputable def increment (R : FourthAction S) (e : ExpChart G L) (α : L →ₗ[ℝ] Fourth μ)
    (g : G) := ∫ t : ℝ in 0..1, arc R e α (e.exp.symm g) t

omit [IsTopologicalGroup G] in
theorem arc_cont (x : L) : Continuous (arc R e α x) :=
  (R.strong _).comp (e.exp.continuous.comp (continuous_id.smul continuous_const))

omit [IsTopologicalGroup G] in
theorem embed_increment (g : G) : embed (increment R e α g) =
    Scalar.integral e S (lower α) g := by
  rw [increment,← embed.intervalIntegral_comp_comm ((arc_cont _).intervalIntegrable _ _)]
  simp only [arc,← R.lift]
  rfl

omit [IsTopologicalGroup G] in
theorem increment_cont [FiniteDimensional ℝ L] : Continuous (increment R e α) := by
  let T (u : L × ℝ) := (R.T (e.exp (u.2 • u.1))).comp α.toContinuousLinearMap
  have hc : Continuous T := by
    apply (contDiff_zero (𝕜 := ℝ)).mp
    apply contDiff_clm_apply_iff.mpr
    intro x
    exact contDiff_zero.mpr ((R.strong (α x)).comp
      (e.exp.continuous.comp (continuous_snd.smul continuous_fst)))
  have hh : Continuous (Function.uncurry (arc R e α)) := hc.clm_apply continuous_fst
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) hh 0 1).comp e.exp.symm.continuous

end QINilpotent.PaperI.Window
