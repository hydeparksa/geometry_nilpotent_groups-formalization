module

public import QINilpotent.PaperII.Admissible.Localisation
public import QINilpotent.PaperII.Admissible.Agreement

/-! Admissible sets for a projected map. Invertibility of the Pansu
differential will be required separately when extracting the branches. -/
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

structure Law (H : Stratified e D i c) (μ : Measure G) (F : G → G) (s : Set G) : Prop where
  lip : LocallyLipschitz F
  measurable : MeasurableSet s
  free : ∀ v, divFree μ e i (s.indicator (H.cofactorField F v))

theorem Law.all (H : Stratified e D i c) (μ : Measure G) [IsHaarMeasure μ]
    (h : LocallyLipschitz F) : Law H μ F univ := by
  refine ⟨h,MeasurableSet.univ,fun v => ?_⟩
  rw [indicator_univ]
  exact H.cofactor_divergence μ h v

theorem Law.test (h : Law H μ F s) (v : V) (hf : LocallyLipschitz f) (cp : HasCompactSupport f) :
    (∫ x in s, diff e i f x (H.cofactorField F v x) ∂μ) = 0 :=
  test_on H (H.cofactor_field μ h.lip v) h.measurable (h.free v) hf cp

theorem Law.select (h : Law H μ F s) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {u : G → E}
    (hu : LocallyLipschitz u) (d : ∀ᵐ x ∂μ, x ∈ s → diff e i u x = 0)
    {t : Set E} (m : MeasurableSet t) : Law H μ F (s ∩ u ⁻¹' t) := by
  refine ⟨h.lip,h.measurable.inter (m.preimage hu.continuous.measurable),fun v => ?_⟩
  refine Admissible.select H (H.cofactor_field μ h.lip v) h.measurable (h.free v) hu ?_ m
  filter_upwards [d] with x a b
  rw [a b,LinearMap.zero_apply]

omit [FiniteDimensional ℝ V] [SecondCountableTopology G] [IsIsometricSMul G G]
    [LocallyCompactSpace G] [BorelSpace G] [IsHaarMeasure μ] in
theorem Law.congr (h : Law H μ F s) (m : MeasurableSet U) (t : s =ᵐ[μ] U) :
    Law H μ F U := by
  refine ⟨h.lip,m,fun v φ => Eq.trans (integral_congr_ae ?_) (h.free v φ)⟩
  filter_upwards [t] with x a
  by_cases b : x ∈ s
  · have c : x ∈ U := a.mp b
    rw [indicator_of_mem c,indicator_of_mem b]
  have c : x ∉ U := mt a.mpr b
  rw [indicator_of_notMem c,indicator_of_notMem b]

end QINilpotent.PaperII.Admissible
