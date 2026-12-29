module

public import QINilpotent.PaperII.Cartan.Quadratic
public import QINilpotent.PaperII.Cartan.MeanFamily
public import QINilpotent.PaperII.JetComparison.Fixed

/-! At fixed width the integrated Taylor remainder is bounded
by the squared displacement before smoothing. Only the constant
in this estimate need deteriorate as the width tends to zero. -/
@[expose] public section
namespace QINilpotent.PaperII.Cartan
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Forms Weak
open Energy
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    [FiniteDimensional ℝ L] [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    (φ : Mollifier e μ) (H : Stratified e D i c) {F : G → G} {r s : ℝ}
    [LocallyCompactSpace G] [IsIsometricSMul G G] {K : ℝ≥0} {B : G ≃ G}
    [SecondCountableTopology G] [FiniteDimensional ℝ V]
    {P : (L →L[ℝ] L) → ℝ} (hp : HomologyTest e D P)
    {ζ : Kernel e} (hz : Energy.Cut e 1 2 ζ)
    {R S : ℝ} (hw : Energy.Window φ D R) (hR : 0 ≤ R) (hS : 0 ≤ S)

omit [SecondCountableTopology G] [FiniteDimensional ℝ V]
    [LocallyCompactSpace G] [IsIsometricSMul G G] in
theorem jacobian_bound (hf : Continuous F) (hr : 0 < r) (x : G) {M : ℝ}
    (hm : ‖φ.normalSpace H F r x‖ ≤ M) :
    ‖jacobian e (φ.mean H F r) x‖ ≤ ‖D.linear e r‖ * M * ‖D.linear e r⁻¹‖ := by
  have eq : (jacobian e (φ.mean H F r) x).comp (D.linear e r) =
      (D.linear e r).comp (φ.normalSpace H F r x) :=
    ContinuousLinearMap.ext fun v => (φ.normal_space H hf hr x v).symm
  refine (undo H hr _).trans ?_
  rw [eq]
  exact mul_le_mul_of_nonneg_right (((D.linear e r).opNorm_comp_le _).trans
    (mul_le_mul_of_nonneg_left hm (norm_nonneg _))) (norm_nonneg _)

include hp hz hw hR hS in
omit [FiniteDimensional ℝ V] in
theorem fixed_remainder (h0 : P (ContinuousLinearMap.id ℝ L) = 0)
    (K : ℝ≥0) (hr : 0 < r) (hr' : r ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : G → G, LipschitzWith K F →
      (∀ y ∈ closedBall (1 : G) (2+R), ‖Stratified.displacement e F y‖ ≤ S) →
      ‖remainder μ ζ P (φ.mean H F r)‖ ≤ C * logMass μ e F (2+R) := by
  obtain ⟨A,ha,a⟩ := fixed_estimate φ H hw hR hS hr hr'
  obtain ⟨B,_,_,_,b⟩ := displacement_estimate φ H hw hR hS
  obtain ⟨M,_,_,_,m⟩ := pointwise_normal φ H hw K
  obtain ⟨C,hc,d⟩ := hp.quadratic H h0 B (‖D.linear e r‖ * M * ‖D.linear e r⁻¹‖)
  refine ⟨C*A*μ.real (tsupport ζ.val),by positivity,fun F hf hF => ?_⟩
  have sm := φ.smooth_at_scale H hf.continuous hr
  rw [hp.remainder_formula H μ sm ζ,← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := tsupport ζ.val) (fun x hx => by rw [image_eq_zero_of_notMem_tsupport hx,zero_mul]),
    mul_right_comm, mul_assoc C A]
  refine norm_setIntegral_le_of_norm_le_const (test_compact ζ |>.measure_lt_top) ?_
  intro x hx
  have e1 := d _ sm x ((b F hf.continuous hF r hr hr').1 x (hz.support hx))
    (jacobian_bound φ H hf.continuous hr x (m F hf r hr x).1.1)
  rw [norm_mul,Real.norm_of_nonneg (hz.range x).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hz.range x).2).trans
    (e1.trans (mul_le_mul_of_nonneg_left (a F hf.continuous hF x (hz.support hx)) hc))

end QINilpotent.PaperII.Cartan
