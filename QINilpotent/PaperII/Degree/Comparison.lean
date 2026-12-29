module

public import QINilpotent.PaperII.Degree.Approximation

/-! The signed integral of a locally Lipschitz map is the ordinary
degree pairing. Every sufficiently close smooth approximation on the
transition region gives exactly this value. -/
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
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V]
    {χ η : Kernel e}

include H in
theorem smooth_comparison [MeasurableSpace L] [BorelSpace L]
    (hf : LocallyLipschitz F) (hp : covers F χ η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ g : L → L, ContDiff ℝ ∞ g →
      (∀ x ∈ tsupport (fderiv ℝ (value χ)), dist (g x) (inChart e F x) < ε) →
      chartIntegral (μ.map e.exp.symm) (value χ) (value η) g = signedIntegral μ e D F η := by
  have := haar_log e D μ H.smooth
  obtain ⟨ε,pos,h⟩ := stable (μ.map e.exp.symm) (value_smooth χ) (value_compact χ)
    (value_smooth η) (inChart_continuous e hf.continuous) hp.chart
  refine ⟨ε,pos,fun g hg bg => ?_⟩
  obtain ⟨φ,_⟩ := Mollifier.small e μ (univ_mem (f := 𝓝 (1 : G)))
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) (integral_approx H φ hf hp)
  filter_upwards [self_mem_nhdsWithin,
    uniform_chart H φ hf ((value_compact χ).fderiv ℝ).isCompact pos] with r hr b
  exact h g _ hg (φ.smooth_at_scale H hf.continuous hr) bg b

include H in
theorem comparison (hf : LocallyLipschitz F) (hp : covers F χ η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ f : G → G, LocallyLipschitz f → covers f χ η →
      (∀ x ∈ tsupport (fderiv ℝ (value χ)), dist (inChart e f x) (inChart e F x) < ε) →
      signedIntegral μ e D f η = signedIntegral μ e D F η := by
  let : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  obtain ⟨ε,pos,h⟩ := smooth_comparison H μ hf hp
  refine ⟨ε/2,half_pos pos,fun f l c b => ?_⟩
  obtain ⟨φ,_⟩ := Mollifier.small e μ (univ_mem (f := 𝓝 (1 : G)))
  refine tendsto_nhds_unique (integral_approx H φ l c) (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin,
    uniform_chart H φ l ((value_compact χ).fderiv ℝ).isCompact (half_pos pos)] with r hr bd
  exact (h _ (φ.smooth_at_scale H l.continuous hr) fun x hx =>
    (dist_triangle _ (inChart e f x) _).trans_lt ((add_lt_add (bd x hx) (b x hx)).trans_eq
      (add_halves ε))).symm

end QINilpotent.PaperII.Degree
