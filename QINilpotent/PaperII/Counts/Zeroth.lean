module

public import QINilpotent.PaperII.Counts.Constant
public import QINilpotent.PaperII.Moments.Zeroth

/-! The forward implication follows from the zeroth moment.
In particular the unweighted count is locally constant. -/
@[expose] public section
namespace QINilpotent.PaperII.Counts
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible Fibres

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [FiniteDimensional ℝ L] {F : G → G}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V]
    {x : G} {v : V} {s U W : Set G} {a b f g : G → ℝ} {Y : G → V}
    {k l : ℝ≥0} {p : ℕ → G → ℝ}

theorem of_law (h : Law H μ F s) : Local μ F (s.indicator (signed e D F)) := by
  intro U W w
  let d : Moments.Data H μ F s U W := ⟨h,w⟩
  obtain ⟨a,t⟩ := Moments.zeroth d
  refine ⟨a,of_tests (e := e) h.lip.continuous.measurable w.target ?_ ?_⟩
  · intro φ
    have m := d.int (continuous_const (y := (1:ℝ))) φ
    simp only [one_mul,← restrict_restrict h.measurable] at m
    refine ((integrable_indicator_iff h.measurable).mpr m).congr (ae_of_all _ fun x => ?_)
    exact indicator_mul_right s (fun y => φ.val (F y)) (signed e D F)
  intro φ
  have z := t φ
  simp only [one_mul] at z
  rw [← z,← restrict_restrict h.measurable,← integral_indicator h.measurable]
  simp only [indicator_mul_right]

end QINilpotent.PaperII.Counts
