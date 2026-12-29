module

public import QINilpotent.PaperII.PlaneCR.Tube

/-! Uniform Lipschitz bounds for the translated test and
measurability of its differential times a merely integrable density. -/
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
variable [FiniteDimensional ℝ L] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    [IsHaarMeasure μ] [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    {m n : G → ℂ}

noncomputable def term (e : ExpChart G L) (i : V →ₗ[ℝ] L) (T : ℂ →L[ℝ] V)
    (a : G → ℝ) (m : G → ℂ) (z : ℂ) (x : G) := slide e i T a z x • m x

omit [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] in
theorem bound (H : Stratified e D i c) (p : Flat e i T) (φ : Test e U) :
    ∃ C : ℝ, ∀ (m : G → ℂ) (x : G) (z u : ℂ),
      ‖term e i T φ.val m z x - term e i T φ.val m u x‖ ≤ (C * ‖m x‖) * ‖z-u‖ := by
  obtain ⟨K,b⟩ := p.lip H 1
  obtain ⟨J,t⟩ := Leaf.compact_lip_at 1 (compact_ball_one D)
    (local_smooth H (test_smooth φ)) (test_compact φ)
  refine ⟨(J:ℝ)*K,fun m x z u => ?_⟩
  have r : dist (sheet e i T x (-z)) (sheet e i T x (-u)) ≤ (K:ℝ) * ‖z-u‖ := by
    rw [← dist_eq_norm]
    simpa only [sheet,dist_mul_left,dist_neg_neg] using b.dist_le_mul (-z) (-u)
  rw [term,term,← sub_smul,norm_smul,← dist_eq_norm]
  exact (mul_le_mul_of_nonneg_right ((t.dist_le_mul _ _).trans
    (mul_le_mul_of_nonneg_left r (coe_nonneg J))) (norm_nonneg _)).trans_eq (by ring)

omit [FiniteDimensional ℝ L] [LocallyCompactSpace G] [SecondCountableTopology G]
    [IsHaarMeasure μ] [IsTopologicalGroup G] [IsIsometricSMul G G] in
theorem measurable_rate (i : V →ₗ[ℝ] L) (T : ℂ →L[ℝ] V) (law : smoothLaw e)
    (h : Weak.smooth e a) (l : Integrable m μ) (z : ℂ) :
    AEStronglyMeasurable (fun x => (rate e i T a z x).smulRight (m x)) μ := by
  let Q := ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℂ ℂ
  have c : Continuous (fun p : (ℂ →L[ℝ] ℝ) × ℂ => Q p.1 p.2) :=
    (Q.continuous.comp continuous_fst).clm_apply continuous_snd
  have g := c.comp_aestronglyMeasurable
    ((rate_cont law i T h z).aestronglyMeasurable.prodMk l.aestronglyMeasurable)
  exact g.congr (ae_of_all _ fun x => by ext; rfl)

omit [FiniteDimensional ℝ L] [LocallyCompactSpace G] [SecondCountableTopology G]
    [IsHaarMeasure μ] [IsTopologicalGroup G] [IsIsometricSMul G G] [FiniteDimensional ℝ V] in
theorem term_int (i : V →ₗ[ℝ] L) (T : ℂ →L[ℝ] V) (law : smoothLaw e)
    (φ : Test e U) (l : Integrable m μ) (z : ℂ) : Integrable (term e i T φ.val m z) μ := by
  obtain ⟨C,c⟩ := (test_cont φ).bounded_above_of_compact_support (test_compact φ)
  exact l.bdd_smul C (slide_smooth law (test_smooth φ) i T z).continuous.aestronglyMeasurable
    (ae_of_all _ fun x => c _)

end QINilpotent.PaperII.PlaneCR
