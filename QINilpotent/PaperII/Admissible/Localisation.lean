module

public import QINilpotent.PaperII.Admissible.Multipliers

/-! Localisation of a divergence identity in one fixed direction.
No invertibility hypothesis enters this step. -/
@[expose] public section
namespace QINilpotent.PaperII.Admissible
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff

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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u w : G → E}

variable [FiniteDimensional ℝ E]

theorem annihilates (H : Stratified e D i c) (h : LocalField μ Y) (ms : MeasurableSet s)
    (z : divFree μ e i (s.indicator Y)) (hu : LocallyLipschitz u)
    (d : ∀ᵐ x ∂μ, x ∈ s → diff e i u x (Y x) = 0) (φ : Kernel e) :
    Annihilates (μ.restrict s) u (fun x => diff e i φ.val x (Y x)) := by
  intro P hp
  have t := (hp.of_le (m := 1) (by simp)).locallyLipschitz.comp hu
  have q := local_smooth H (test_smooth φ)
  refine Eq.trans (integral_congr_ae ?_) (test_on H h ms z
    (mul_local t q) (test_compact φ).mul_left)
  apply (ae_restrict_iff' ms).mpr
  filter_upwards [diff_mul H μ t q,chain H μ hu (hp.differentiable (by simp)),d] with x a b c
  intro m
  rw [a,b]
  simp only [LinearMap.add_apply,LinearMap.smul_apply,LinearMap.comp_apply,c m,map_zero,
    mul_zero,zero_add,smul_eq_mul,Function.comp_apply]

theorem localisation (H : Stratified e D i c) (h : LocalField μ Y) (ms : MeasurableSet s)
    (z : divFree μ e i (s.indicator Y)) (hu : LocallyLipschitz u)
    (d : ∀ᵐ x ∂μ, x ∈ s → diff e i u x (Y x) = 0)
    [MeasurableSpace E] [BorelSpace E] {q : E → ℝ} (m : Measurable q)
    {C : ℝ} (b : ∀ y, ‖q y‖ ≤ C) :
    divFree μ e i (s.indicator fun x => q (u x) • Y x) := by
  intro φ
  have t := (pairing H h (local_smooth H (test_smooth φ)) (test_compact φ) le_rfl).1
  have w := (annihilates H h ms z hu d φ).bounded hu.continuous.measurable t.integrableOn m b
  rw [← integral_indicator ms] at w
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => ?_)) w
  by_cases a : x ∈ s <;> simp [a,diff_smooth (stratifiedLaw H) i (test_smooth φ)]

theorem select (H : Stratified e D i c) (h : LocalField μ Y) (ms : MeasurableSet s)
    (z : divFree μ e i (s.indicator Y)) (hu : LocallyLipschitz u)
    (d : ∀ᵐ x ∂μ, x ∈ s → diff e i u x (Y x) = 0)
    [MeasurableSpace E] [BorelSpace E] {t : Set E} (m : MeasurableSet t) :
    divFree μ e i ((s ∩ u ⁻¹' t).indicator Y) := by
  have q := localisation H h ms z hu d (measurable_const.indicator m)
    (show ∀ y, ‖t.indicator (fun _ => (1:ℝ)) y‖ ≤ 1 from fun y =>
      (norm_indicator_le_norm_self _ _).trans norm_one.le)
  convert q using 1
  funext x
  by_cases a : x ∈ s <;> by_cases b : u x ∈ t <;> simp [a,b]

end QINilpotent.PaperII.Admissible
