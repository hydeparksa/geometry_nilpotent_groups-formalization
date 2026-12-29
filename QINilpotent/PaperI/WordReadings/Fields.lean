module

public import QINilpotent.PaperI.WordReadings.Laws

/-! Pointwise cocycle laws suffice for all the word constructions. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G] [IsIsometricSMul G G]
    {D : Dilations G} {K J : ℝ≥0}
variable {L V : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {c : ℕ} (H : Stratified e D i c)
    [FiniteDimensional ℝ L]
    [FiniteDimensional ℝ V]
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {O : Origins μ G} {f : Ω → G → V}

omit [IsIsometricSMul G G] [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
theorem FirstPaths.of_rule [SecondCountableTopology G]
    (lip : ∀ ω, LipschitzWith K (f ω)) (one : ∀ ω, f ω 1 = 0)
    (meas : ∀ x, AEStronglyMeasurable (fun ω => f ω x) μ)
    (law : ∀ x y, ∀ᵐ ω ∂μ, f ω (x*y) = f ω x + f (O.move x ω) y) :
    FirstPaths K O f := by
  refine ⟨lip,one,meas,fun x => ?_⟩
  open TopologicalSpace in
    filter_upwards [ae_all_iff.mpr (fun n => law x (denseSeq G n))] with ω h
  have hc : Continuous (fun y => f ω (x*y)) :=
    (lip ω).continuous.comp (continuous_const.mul continuous_id)
  have hc' : Continuous (fun y => f ω x + f (O.move x ω) y) :=
    continuous_const.add (lip _).continuous
  exact congrFun ((TopologicalSpace.denseRange_denseSeq G).equalizer hc hc' (funext h))

end QINilpotent.PaperI.Geometry
