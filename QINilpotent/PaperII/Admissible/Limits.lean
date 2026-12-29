module

public import QINilpotent.PaperII.Admissible.Slopes

/-! Uniformly Lipschitz approximation gives convergence of horizontal
derivatives against any bounded measurable coefficient of compact support. -/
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

omit [FiniteDimensional ℝ V] in
theorem test_limit (H : Stratified e D i c) (hp : ∀ n, LipschitzWith k (p n))
    (hf : LipschitzWith k f) (lim : ∀ x, Tendsto (fun n => p n x) atTop (𝓝 (f x)))
    (φ : Kernel e) (v : V) :
    Tendsto (fun n => ∫ x, φ.val x * slope e (i v) (p n) x ∂μ) atTop
      (𝓝 (∫ x, φ.val x * slope e (i v) f x ∂μ)) := by
  simp_rw [← smul_eq_mul,H.slope_ibp μ v (hp _).locallyLipschitz,
    H.slope_ibp μ v hf.locallyLipschitz,smul_eq_mul]
  apply Tendsto.neg
  let ψ := testField (stratifiedLaw H) univ (i v) φ
  have t := test_compact ψ
  have d := test_cont ψ
  obtain ⟨R,b⟩ := (lim 1).norm.bddAbove_range
  have bd (n : ℕ) (x : G) : ‖p n x‖ ≤ (k:ℝ) * dist x 1 + R := by
    rw [← dist_zero_right]
    refine (dist_triangle _ (p n 1) 0).trans (add_le_add ((hp n).dist_le_mul _ _) ?_)
    rw [dist_zero_right]
    exact b (mem_range_self n)
  refine tendsto_integral_of_dominated_convergence (fun x => ‖ψ.val x‖ * ((k:ℝ) * dist x 1 + R))
    (fun n => (d.mul (hp n).continuous).aestronglyMeasurable) ?_ ?_ ?_
  · exact (d.norm.mul ((continuous_const.mul
      (continuous_id.dist continuous_const)).add continuous_const)).integrable_of_hasCompactSupport
      t.norm.mul_right
  · intro n
    filter_upwards with x
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (bd n x) (norm_nonneg _)
  filter_upwards with x using tendsto_const_nhds.mul (lim x)

omit [FiniteDimensional ℝ V] in
theorem slope_limit (H : Stratified e D i c) (hp : ∀ n, LipschitzWith k (p n))
    (hf : LipschitzWith k f) (lim : ∀ x, Tendsto (fun n => p n x) atTop (𝓝 (f x)))
    (ha : LocalField μ a) (hs : IsCompact s) (v : V) :
    Tendsto (fun n => ∫ x, s.indicator a x * slope e (i v) (p n) x ∂μ) atTop
      (𝓝 (∫ x, s.indicator a x * slope e (i v) f x ∂μ)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨C,hC,bd⟩ := slope_bound H k v
  obtain ⟨φ,hφ⟩ := smooth_test H ha hs (div_pos (div_pos he (by norm_num : (0:ℝ) < 3)) hC)
  have ia := (ha.integrable.integrableOn_isCompact hs).integrable_indicator hs.measurableSet
  have ib := (test_cont φ).integrable_of_hasCompactSupport (test_compact φ) (μ := μ)
  have close (g : G → ℝ) (hg : LipschitzWith k g) :
      dist (∫ x, s.indicator a x * slope e (i v) g x ∂μ)
        (∫ x, φ.val x * slope e (i v) g x ∂μ) < ε / 3 :=
    (integral_dist (slope_measurable e (i v) hg.continuous).aestronglyMeasurable
      (bd _ hg) ia ib).trans_lt ((lt_div_iff₀' hC).mp hφ)
  filter_upwards [Metric.tendsto_nhds.mp (test_limit (μ := μ) H hp hf lim φ v)
    (ε/3) (by positivity)] with n hn
  refine lt_of_le_of_lt (dist_triangle _ (∫ x, φ.val x * slope e (i v) (p n) x ∂μ) _) ?_
  have t := dist_triangle (∫ x, φ.val x * slope e (i v) (p n) x ∂μ)
    (∫ x, φ.val x * slope e (i v) f x ∂μ) (∫ x, s.indicator a x * slope e (i v) f x ∂μ)
  have j := close f hf
  rw [dist_comm] at j
  linarith [close _ (hp n)]

end QINilpotent.PaperII.Admissible
