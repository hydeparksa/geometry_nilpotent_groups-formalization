module

public import QINilpotent.PaperII.Degree.Tangent

/-! Retain the source cut-off in the integral of a nearby map.
Only the limiting map has to carry every preimage of the target
support into the plateau of the cut-off. -/
@[expose] public section
namespace QINilpotent.PaperII.LocalDegree
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open Degree

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L] {F : G → G}
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V]
    {x : G} {v : V} {s U W : Set G} {a b f g : G → ℝ} {Y : G → V}
    {k l : ℝ≥0} {p : ℕ → G → ℝ}
    {K : Set G} {r t u : ℝ} {w : G} {C : ℝ≥0}
    {S : Set G} {d ε : ℝ}
    {A : G →* G} {χ η : Kernel e}

include H in
theorem approximation [MeasurableSpace L] [BorelSpace L] (φ : Mollifier e μ)
    (l : LocallyLipschitz F) (χ η : Kernel e) :
    Tendsto (fun r => chartIntegral (μ.map e.exp.symm) (value χ) (value η)
      (inChart e (φ.mean H F r))) (𝓝[>] 0)
      (𝓝 (∫ x, χ.val x * (η.val (F x) * signed e D F x) ∂μ)) := by
  have lim := φ.integral_limit H (density_weight e D χ.val η.val H.dimension) le_rfl
    (density_cont (test_cont χ) (test_cont η)) l (test_compact χ).isCompact
  have z (y : G) (hy : y ∉ tsupport χ.val) (T : G → G) :
      smoothValue e (density χ.val η.val) T y = 0 := by
    rw [smoothValue,Degree.density,image_eq_zero_of_notMem_tsupport hy,zero_mul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx =>
    show gradedValue e D (density χ.val η.val) F x = 0 by
      rw [gradedValue,Degree.density,image_eq_zero_of_notMem_tsupport hx,zero_mul])] at lim
  refine lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => z x hx _),
    integral_chart_eq H μ χ η (φ.smooth_at_scale H l.continuous hr)]

include H in
theorem close (l : LocallyLipschitz F) (hp : covers F χ η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ g : G → G, LocallyLipschitz g →
      (∀ x ∈ tsupport (fderiv ℝ (value χ)), dist (inChart e g x) (inChart e F x) < ε) →
      (∫ x, χ.val x * (η.val (g x) * signed e D g x) ∂μ) = signedIntegral μ e D F η := by
  let : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  obtain ⟨ε,pos,h⟩ := smooth_comparison H μ l hp
  refine ⟨ε/2,half_pos pos,fun g t b => ?_⟩
  obtain ⟨φ,_⟩ := Mollifier.small e μ (univ_mem (f := 𝓝 (1 : G)))
  refine tendsto_nhds_unique (approximation H μ φ t χ η) (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin,
    uniform_chart H φ t ((value_compact χ).fderiv ℝ).isCompact (half_pos pos)] with r hr bd
  exact (h _ (φ.smooth_at_scale H t.continuous hr) fun x hx =>
    (dist_triangle _ (inChart e g x) _).trans_lt ((add_lt_add (bd x hx) (b x hx)).trans_eq
      (add_halves ε))).symm

end QINilpotent.PaperII.LocalDegree
