module

public import QINilpotent.PaperII.LineArea.Area
public import QINilpotent.PaperII.Counts.Zeroth

/-! An injective sheet is the entire inverse image of its target
inside its window. Its flux is therefore the signed area of its tube
multiplied by the count on that window. -/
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

variable (q : Sheet H F f v K)

omit [LocallyCompactSpace G] [IsIsometricSMul G G] [FiniteDimensional ℝ V]
    [SecondCountableTopology G] [BorelSpace G] [IsHaarMeasure μ] in
theorem entire : F ⁻¹' (F '' K) ∩ q.source = K := by
  ext x
  constructor
  · rintro ⟨⟨y,m,e⟩,b⟩
    exact (unique (q.fits y m) b e.symm).symm ▸ m
  exact fun h => ⟨mem_image_of_mem F h,(q.fits x h).source⟩

omit [LocallyCompactSpace G] [IsIsometricSMul G G] [FiniteDimensional ℝ V]
    [SecondCountableTopology G] [IsHaarMeasure μ] in
theorem transport (u : Continuous F)
    (z : Counts.Constant μ F (s.indicator (signed e D F)) q.source q.target r) :
    (∫ x in K, s.indicator (flux H F f v) x ∂μ) = r * ∫ y in F '' K, q.d y ∂μ := by
  obtain ⟨M,h⟩ := q.bound
  have a : F '' K ⊆ q.target := image_subset_iff.mpr (fun x m => (q.fits x m).target)
  have bd : ∀ y ∈ F '' K, ‖q.d y‖ ≤ M := forall_mem_image.mpr h
  have w := z (q.compact.image u) a q.meas ⟨M,bd⟩
  rw [q.entire] at w
  refine Eq.trans ?_ w
  apply setIntegral_congr_fun q.compact.measurableSet
  intro x m
  by_cases t : x ∈ s
  · simp only [indicator_of_mem t,q.agrees x m,pairing (q.regular x m)]
  simp [t]

noncomputable def contribution (r : ℝ) :=
  (tube H.horizontal v F f K).indicator (fun _ => q.orientation * r)

theorem contribution_integral (c : Coordinate H.horizontal v τ) (u : Continuous F)
    (a : Continuous f)
    (z : Counts.Constant μ F (s.indicator (signed e D F)) q.source q.target r) :
    (∫ p, q.contribution r p ∂product μ τ) =
      ∫ x in K, s.indicator (flux H F f v) x ∂μ := by
  rw [contribution,integral_indicator_const _ (Swept.measurable H v u a q.compact),
    smul_eq_mul,q.transport u z,q.volume_signed μ c u a]
  ring

theorem contribution_integrable (c : Coordinate H.horizontal v τ) (u : Continuous F)
    (a : Continuous f) (r : ℝ) :
    Integrable (q.contribution r) (product μ τ) :=
  (integrable_indicator_iff (Swept.measurable H v u a q.compact)).mpr
    (integrableOn_const (q.finite μ c u a).ne)

theorem contribution_norm (c : Coordinate H.horizontal v τ) (u : Continuous F)
    (a : Continuous f)
    (z : Counts.Constant μ F (s.indicator (signed e D F)) q.source q.target r) :
    (∫ p, ‖q.contribution r p‖ ∂product μ τ) ≤
      ∫ x in K, ‖s.indicator (flux H F f v) x‖ ∂μ := by
  refine le_trans (b := ‖∫ p, q.contribution r p ∂product μ τ‖) ?_ ?_
  · have m := Swept.measurable H v u a q.compact
    simp only [contribution,norm_indicator_eq_indicator_norm,integral_indicator_const _ m,
      smul_eq_mul,norm_mul,Real.norm_of_nonneg measureReal_nonneg,le_refl]
  rw [q.contribution_integral c u a z]
  exact norm_integral_le_integral_norm _

end QINilpotent.PaperII.Crossing.Sheet
