module

public import QINilpotent.PaperII.PlaneCR.Trace

/-! Cauchy extension commutes with the pairing against a fixed
test. The bound required for Fubini depends on the interior point
and is uniform around the circle. -/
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

noncomputable def boundary (e : ExpChart G L) (i : V →ₗ[ℝ] L) (T : ℂ →L[ℝ] V)
    (m : G → ℂ) (R : ℝ) (z : ℂ) (p : G × ℝ) :=
  kernel R z p.2 * m (sheet e i T p.1 (circleMap 0 R p.2))

noncomputable def representative (e : ExpChart G L) (i : V →ₗ[ℝ] L) (T : ℂ →L[ℝ] V)
    (m : G → ℂ) (R : ℝ) (x : G) := extension R (fun z => m (sheet e i T x z))

theorem boundary_int (e : ExpChart G L) (i : V →ₗ[ℝ] L) (T : ℂ →L[ℝ] V)
    (h : Measurable m) (l : Integrable m μ) (p : 0 < R) (a : z ∈ ball (0:ℂ) R) :
    Integrable (boundary e i T m R z) (μ.prod (volume.restrict angles)) := by
  have k : IsCompact angles := isCompact_Icc
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict angles) :=
    ⟨by rw [restrict_apply_univ]; exact k.measure_lt_top⟩
  have b := along (ν := volume.restrict angles) e i T h l (continuous_circleMap 0 R).measurable
  have c := kernel_cont p a
  obtain ⟨C,mC⟩ := k.exists_bound_of_continuousOn c.continuousOn
  exact b.bdd_mul ((c.measurable.comp measurable_snd).aestronglyMeasurable) (c := C)
    (quasiMeasurePreserving_snd.ae ((ae_restrict_mem k.measurableSet).mono fun _ ht => mC _ ht))

theorem interchange (e : ExpChart G L) (i : V →ₗ[ℝ] L) (T : ℂ →L[ℝ] V)
    (h : Measurable m) (l : Integrable m μ) (p : 0 < R) (a : z ∈ ball (0:ℂ) R)
    (φ : Test e U) :
    (∫ x, φ.val x • representative e i T m R x z ∂μ) =
      extension R (pair μ e i T φ.val m) z := by
  obtain ⟨C,t⟩ := (test_cont φ).bounded_above_of_compact_support (test_compact φ)
  have b := (boundary_int e i T h l p a).bdd_smul C
    ((test_cont φ).measurable.comp measurable_fst).aestronglyMeasurable
    (ae_of_all _ fun y => t y.1)
  have eq := integral_integral_swap (f := fun x r => φ.val x • boundary e i T m R z (x,r)) b
  simp only [boundary,integral_smul] at eq
  refine eq.trans ?_
  rw [extension]
  apply integral_congr_ae
  filter_upwards with r
  rw [pair,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => (mul_smul_comm _ _ _).symm)

end QINilpotent.PaperII.PlaneCR
