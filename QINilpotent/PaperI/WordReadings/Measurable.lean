module

public import QINilpotent.PaperI.WordReadings.Dense

/-! The lifted endpoint is measurable from the evaluations of the original path. -/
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

open TopologicalSpace
variable (F : FirstPaths K O f)
include F

theorem FirstPaths.meas_lift (w : List V) :
    AEStronglyMeasurable (lifted H f w) μ := by
  let _ := e.exp.symm.secondCountableTopology
  let _ := borel V
  have : BorelSpace V := ⟨rfl⟩
  let d := denseSeq G
  let u := fun ω n => f ω (d n)
  let A := Set.range u
  let g : A → G → V := fun y => f y.property.choose
  have eq (y : A) (n : ℕ) : g y (d n) = y.val n := congrFun y.property.choose_spec n
  have lip (y : A) : LipschitzWith K (g y) := F.lip _
  have ct : Continuous (fun y : A => travel H (g y) w) := by
    refine continuous_iff_continuousAt.mpr fun y => travel_tendsto H (lip y) (g := g)
      (Eventually.of_forall lip) (dense_limit (denseRange_denseSeq G) (lip y) lip ?_) w
    intro n
    change Tendsto (fun u => g u (d n)) _ (𝓝 (g y (d n)))
    simp only [eq]
    exact ((continuous_apply n).comp continuous_subtypeVal).continuousAt
  have m : AEMeasurable u μ := aemeasurable_pi_iff.mpr fun n => (F.meas _).aemeasurable
  have m' : AEMeasurable (Set.rangeFactorization u) μ := AEMeasurable.subtype_mk m
  have id (ω : Ω) : g (Set.rangeFactorization u ω) = f ω :=
    (denseRange_denseSeq G).equalizer ((lip _).continuous) (F.lip ω).continuous
      (funext fun n => eq _ n)
  apply (ct.aestronglyMeasurable.comp_aemeasurable m').congr
  exact Eventually.of_forall fun ω => congrArg (fun v => travel H v w) (id ω)

end QINilpotent.PaperI.Geometry
