module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import QINilpotent.PaperII.Scale.Limit

/-! Integrate to width zero. Passing from logarithmic to ordinary
width cancels the scale factor in the derivative. The mean value
estimate is uniform as the lower endpoint tends to zero. -/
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

theorem compare_widths {u v : ℝ → ℝ} {M t w : ℝ} (ht : 0 < t)
    (hu : ∀ s, HasDerivAt (fun y => u (Real.exp y)) (v (Real.exp s)) s)
    (hv : ∀ r ∈ Ioc 0 t, ‖v r‖ ≤ M*r) (lim : Tendsto u (𝓝[>] 0) (𝓝 w)) :
    ‖w - u t‖ ≤ M*t := by
  have der (r : ℝ) (hr : 0 < r) : HasDerivAt u (v r * r⁻¹) r := by
    have d := (hu (Real.log r)).comp (h := Real.log) r (Real.hasDerivAt_log hr.ne')
    rw [Real.exp_log hr] at d
    refine d.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hr] with x hx using congrArg u (Real.exp_log hx).symm
  have hm := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hv t (right_mem_Ioc.mpr ht))) ht
  apply le_of_tendsto (lim.sub_const (u t)).norm
  filter_upwards [Ioo_mem_nhdsGT ht] with r hr
  have b (x) (hx : x ∈ Icc r t) : ‖v x * x⁻¹‖ ≤ M := by
    have hx' := hr.1.trans_le hx.1
    rw [norm_mul,Real.norm_of_nonneg (inv_nonneg.mpr hx'.le),← div_eq_mul_inv]
    exact (div_le_iff₀ hx').mpr (hv x ⟨hx',hx.2⟩)
  have he := (convex_Icc r t).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := u) (f' := fun x => v x * x⁻¹)
    (fun x (hx : x ∈ Icc r t) => (der x (hr.1.trans_le hx.1)).hasDerivWithinAt)
    b (right_mem_Icc.mpr hr.2.le) (left_mem_Icc.mpr hr.2.le)
  rw [norm_sub_rev r,Real.norm_of_nonneg (sub_nonneg.mpr hr.2.le)] at he
  exact he.trans (mul_le_mul_of_nonneg_left (sub_le_self _ hr.1.le) hm)

include hp hz hw hR hS in
theorem integrated_scale (h0 : P (ContinuousLinearMap.id ℝ L) = 0) (K : ℝ≥0) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 ≤ A ∧ ∀ U, T ≤ U →
      ∀ B : G ≃ G, LipschitzWith K B →
      (∀ y ∈ closedBall (1 : G) (2+R), ‖Stratified.displacement e B y‖ ≤ S) →
      ‖testIntegral μ D ζ P B + linearTerm μ ζ P (Stratified.displacement e B)‖ ≤
        ε * energy H μ B U + A * logMass μ e B (2+R) := by
  obtain ⟨T,C,ht,hc,h⟩ := red_scale φ H hp hz hw hR hS K
  refine ⟨T,ht,fun ε he => ?_⟩
  obtain ⟨s,hs,hs'⟩ := exists_pos_mul_lt he (2*C)
  let t := min s 1
  have ht0 : 0 < t := lt_min hs zero_lt_one
  have ht1 : t ≤ 1 := min_le_right _ _
  have small : 2*C*t ≤ ε := (mul_le_mul_of_nonneg_left (min_le_left s 1)
    (by positivity : 0 ≤ 2*C)).trans hs'.le
  obtain ⟨A,ha,a⟩ := fixed_remainder φ H hp hz hw hR hS h0 K ht0 ht1
  refine ⟨A+C*t,by positivity,fun U hu B hf k => ?_⟩
  let E := energy H μ B U
  let W := logMass μ e B (2+R)
  have e0 : 0 ≤ E := energy_nonneg H μ B U
  have w0 : 0 ≤ W := log_nonneg e B _
  have join : Real.sqrt W * Real.sqrt E ≤ E + W := by
    nlinarith [Real.sq_sqrt e0,Real.sq_sqrt w0,sq_nonneg (Real.sqrt W - Real.sqrt E)]
  have along := compare_widths (u := fun r => remainder μ ζ P (φ.mean H B r))
    (v := rate φ H ζ P B) (M := C*(E+Real.sqrt W*Real.sqrt E))
    ht0 (rate_deriv φ H hp ζ hf.continuous)
    (fun r hr => (h U hu B hf k r hr.1 (hr.2.trans ht1)).trans_eq (mul_right_comm _ _ _))
    (remainder_limit φ H hp ζ hf.locallyLipschitz)
  refine (norm_le_norm_sub_add _ (remainder μ ζ P (φ.mean H B t))).trans
    ((add_le_add along (a B hf k)).trans ?_)
  calc
    _ ≤ C*(E+(E+W))*t + A*W := by gcongr
    _ = (2*C*t)*E + (A+C*t)*W := by ring
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_right small e0) _

end QINilpotent.PaperII.Cartan
