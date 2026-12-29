module

public import QINilpotent.PaperII.LineArea.Slab

/-! The area of a single sheet. Integrating the line lengths over
a unit slab gives the integral of the absolute speed on the image. -/
@[expose] public section
namespace QINilpotent.PaperII.Crossing.Sheet
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible Fibres Swept

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c}
    [FiniteDimensional ℝ L] {F : G → G}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V]
    {x : G} {v : V} {s U W : Set G} {a b f g : G → ℝ} {Y : G → V}
    {k l : ℝ≥0} {p : ℕ → G → ℝ}
    {K : Set G} {r t u : ℝ} {w : G} {C : ℝ≥0}
    {S : Set G} {d ε : ℝ} {τ : G → ℝ}
    [IsHaarMeasure μ]

variable (q : Sheet H F f v K) (μ : Measure G) [IsHaarMeasure μ]

noncomputable def product (μ : Measure G) (τ : G → ℝ) :=
  (μ.restrict (slab τ)).prod (volume : Measure ℝ)

omit [LocallyCompactSpace G] [SecondCountableTopology G] [IsIsometricSMul G G]
  [FiniteDimensional ℝ V] in
theorem integrable (u : Continuous F) : IntegrableOn q.d (F '' K) μ := by
  obtain ⟨M,h⟩ := q.bound
  have a := q.compact.image u
  refine IntegrableOn.of_bound a.measure_lt_top q.meas.aestronglyMeasurable M ?_
  filter_upwards [ae_restrict_mem a.measurableSet] with y m
  obtain ⟨x,b,rfl⟩ := m
  exact h x b

theorem area (c : Coordinate H.horizontal v τ) (u : Continuous F) (b : Continuous f) :
    product μ τ (tube H.horizontal v F f K) =
      ∫⁻ y in F '' K, ENNReal.ofReal |q.d y| ∂μ := by
  let : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  have := haar_right e D μ H.smooth
  have k := (q.compact.image u).measurableSet
  let a := fun y => ENNReal.ofReal |q.d y|
  have m : Measurable ((F '' K).indicator a) := ((continuous_abs.measurable.comp q.meas).ennreal_ofReal).indicator k
  rw [product,Measure.prod_apply (Swept.measurable H v u b q.compact),
    ← lintegral_indicator k,← average μ c m]
  apply lintegral_congr
  intro w
  refine (q.width w u).trans ?_
  rw [← lintegral_indicator (q.time_measurable w u)]
  exact lintegral_congr fun _ => indicator_comp_right (g := a) (path H.horizontal w v)

include q in
theorem finite (c : Coordinate H.horizontal v τ) (u : Continuous F) (b : Continuous f) :
    product μ τ (tube H.horizontal v F f K) < ⊤ := by
  rw [q.area μ c u b,← ofReal_integral_eq_lintegral_ofReal
    (q.integrable μ u).abs (Eventually.of_forall fun _ => abs_nonneg _)]
  exact ENNReal.ofReal_lt_top

theorem volume_signed (c : Coordinate H.horizontal v τ) (u : Continuous F) (b : Continuous f) :
    (∫ y in F '' K, q.d y ∂μ) = q.orientation * (product μ τ).real (tube H.horizontal v F f K) := by
  rw [measureReal_def,q.area μ c u b,← integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun _ => abs_nonneg _) (q.integrable μ u).abs.aestronglyMeasurable,
    ← integral_const_mul]
  apply setIntegral_congr_fun (q.compact.image u).measurableSet
  rintro _ ⟨x,h,rfl⟩
  simp only [q.agrees _ h,← q.sign_eq _ h,sign_abs]

end QINilpotent.PaperII.Crossing.Sheet
