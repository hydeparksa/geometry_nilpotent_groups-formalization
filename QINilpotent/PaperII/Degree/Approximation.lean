module

public import QINilpotent.PaperII.Degree.Jacobian

/-! Approximation of the signed image measure. On every fixed compact
set the smooth means converge uniformly in exponential coordinates.
Their volume pullbacks converge in the integral with a cut-off. -/
@[expose] public section
namespace QINilpotent.PaperII.Degree
open Module MeasureTheory Measure Filter Topology Set Metric Forms Weak
open scoped ContDiff
open Stratified

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L] {F : G → G}
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    (φ : Mollifier e μ) [LocallyCompactSpace G] [IsIsometricSMul G G]

theorem uniform_chart (hf : LocallyLipschitz F) {K : Set L} (hk : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ K,
      dist (inChart e (φ.mean H F r) x) (inChart e F x) < ε := by
  have hc := hk.image e.exp.continuous
  obtain ⟨U,hu,hfU,hm⟩ := φ.compact_image H hf hc
  obtain ⟨B,hB,bd⟩ := φ.displacement_bound H hf hc
  obtain ⟨δ,p,l⟩ := Metric.uniformContinuousOn_iff.mp
    (hu.uniformContinuousOn_of_continuous e.exp.symm.continuous.continuousOn) ε hε
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one,Ioo_mem_nhdsGT (div_pos p hB)] with r hr h
  intro x hx
  have hy := mem_image_of_mem e.exp hx
  exact l _ (hm r hr.1 hr.2.le hy) _ (hfU hy) ((bd _ hy r hr.1 hr.2.le).trans_lt
    (by rw [mul_comm]; exact (lt_div_iff₀ hB).mp h.2))

noncomputable def signedIntegral (μ : Measure G) (e : ExpChart G L) (D : Dilations G)
    (F : G → G) (η : Kernel e) :=
  ∫ x, η.val (F x) * signed e D F x ∂μ

def covers (F : G → G) (χ η : Kernel e) :=
  ∀ x, F x ∈ tsupport η.val → χ.val =ᶠ[𝓝 x] fun _ => 1

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] [MeasurableSpace G] [BorelSpace G]
    [LocallyCompactSpace G] [IsIsometricSMul G G] in
theorem covers.chart {χ η : Kernel e} (h : covers F χ η) (x : L)
    (hx : inChart e F x ∈ tsupport (value η)) : value χ =ᶠ[𝓝 x] fun _ => 1 := by
  have hy := tsupport_comp_subset_preimage η.val e.exp.continuous hx
  change e.exp (e.exp.symm (F (e.exp x))) ∈ tsupport η.val at hy
  rw [e.exp.apply_symm_apply] at hy
  exact (h _ hy).comp_tendsto (e.exp.continuous.tendsto x)

variable [SecondCountableTopology G] [FiniteDimensional ℝ V]
    [MeasurableSpace L] [BorelSpace L] {χ η : Kernel e}

theorem integral_approx (hf : LocallyLipschitz F) (hp : covers F χ η) :
    Tendsto (fun r => chartIntegral (μ.map e.exp.symm) (value χ) (value η)
      (inChart e (φ.mean H F r))) (𝓝[>] 0) (𝓝 (signedIntegral μ e D F η)) := by
  have lim := φ.integral_limit H (density_weight e D χ.val η.val H.dimension) le_rfl
    (density_cont (test_cont χ) (test_cont η)) hf (test_compact χ).isCompact
  have eq (x : G) : gradedValue e D (density χ.val η.val) F x =
      η.val (F x) * signed e D F x := by
    by_cases h : F x ∈ tsupport η.val
    · simp only [gradedValue,density,(hp x h).eq_of_nhds,one_mul,signed]
    · simp only [gradedValue,density,image_eq_zero_of_notMem_tsupport h,zero_mul,mul_zero]
  have z (y : G) (hy : y ∉ tsupport χ.val) (T : G → G) :
      smoothValue e (density χ.val η.val) T y = 0 := by
    rw [smoothValue,density,image_eq_zero_of_notMem_tsupport hy,zero_mul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
    show gradedValue e D (density χ.val η.val) F x = 0 by
      rw [gradedValue,density,image_eq_zero_of_notMem_tsupport hx,zero_mul])] at lim
  simp_rw [eq] at lim
  refine lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => z x hx _),
    integral_chart_eq H μ χ η (φ.smooth_at_scale H hf.continuous hr)]

end QINilpotent.PaperII.Degree
