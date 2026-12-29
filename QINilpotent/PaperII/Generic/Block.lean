module

public import QINilpotent.PaperII.Admissible.Differential

/-! Measurability of the entire framed differential. No choice of a
basis adapted to any moving plane is necessary. -/
@[expose] public section
namespace QINilpotent.PaperII.Generic
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L}
    [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℝ V]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {u : G → E}

theorem block_measurable (e : ExpChart G L) (i : V →ₗ[ℝ] L) (h : Continuous u) :
    StronglyMeasurable (fun x => (Admissible.diff e i u x).toContinuousLinearMap) := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let R : (Fin (finrank ℝ V) → E) →ₗ[ℝ] V →L[ℝ] E :=
    { toFun := fun f => ((finBasis ℝ V).constr ℝ f).toContinuousLinearMap
      map_add' := fun f g => by rw [map_add]; rfl
      map_smul' := fun c f => by rw [map_smul]; rfl }
  have m : Measurable (fun x j => Stratified.slope e (i (finBasis ℝ V j)) u x) :=
    Measurable.of_eval fun j => (slope_measurable e _ h).measurable
  exact R.toContinuousLinearMap.continuous.comp_stronglyMeasurable m.stronglyMeasurable

end QINilpotent.PaperII.Generic
