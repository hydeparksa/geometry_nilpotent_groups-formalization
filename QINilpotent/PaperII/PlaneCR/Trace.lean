module

public import QINilpotent.PaperII.PlaneCR.Circle

/-! Integrability of the boundary data follows by averaging over
base points. Here the only property of Haar measure needed is
invariance under right translation. -/
@[expose] public section
namespace QINilpotent.PaperII.PlaneCR
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible Fibres Graph
open Complex

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [FiniteDimensional ℝ V]
    {T : ℂ →L[ℝ] V} {x y : G} {z u : ℂ} {s U W K : Set G} {R : ℝ} {a : G → ℝ}
variable [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    [IsMulRightInvariant μ] [SFinite μ]
    {m n : G → ℂ}

omit [FiniteDimensional ℝ V] [SFinite μ] in
theorem moved (l : Integrable m μ) (e : ExpChart G L) (i : V →ₗ[ℝ] L)
    (T : ℂ →L[ℝ] V) (z : ℂ) :
    Integrable (fun x => m (sheet e i T x z)) μ :=
  (measurePreserving_mul_right μ (e.exp (i (T z)))).integrable_comp_of_integrable l

theorem along {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν]
    (e : ExpChart G L) (i : V →ₗ[ℝ] L) (T : ℂ →L[ℝ] V)
    (h : Measurable m) (l : Integrable m μ) {g : X → ℂ} (b : Measurable g) :
    Integrable (fun p : G × X => m (sheet e i T p.1 (g p.2))) (μ.prod ν) := by
  have a := (h.comp (action_cont e i T).measurable).comp
    (measurable_fst.prodMk (b.comp measurable_snd))
  refine (integrable_prod_iff' a.aestronglyMeasurable).mpr ⟨?_,?_⟩
  · exact ae_of_all _ fun t => moved l e i T (g t)
  exact (integrable_const (μ := ν) (∫ x, ‖m x‖ ∂μ)).congr (ae_of_all _ fun t =>
    (integral_mul_right_eq_self (μ := μ) (fun x => ‖m x‖) (e.exp (i (T (g t))))).symm)

theorem circle (e : ExpChart G L) (i : V →ₗ[ℝ] L) (T : ℂ →L[ℝ] V)
    (h : Measurable m) (l : Integrable m μ) (R : ℝ) :
    ∀ᵐ x ∂μ, CircleIntegrable (fun z => m (sheet e i T x z)) 0 R := by
  have k : IsFiniteMeasure ((volume : Measure ℝ).restrict angles) :=
    ⟨by rw [restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩
  filter_upwards [(along (ν := volume.restrict angles) e i T h l
    (continuous_circleMap 0 R).measurable).prod_right_ae] with x t
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le Real.two_pi_pos.le).mpr t

end QINilpotent.PaperII.PlaneCR
