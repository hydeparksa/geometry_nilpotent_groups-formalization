module

public import QINilpotent.PaperII.Admissible.Approximation
public import QINilpotent.PaperII.Contact.Integration

/-! Uniform slope bounds on a family with a common Lipschitz constant,
and stability of the integral under changes of the coefficient. -/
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

omit [MeasurableSpace G] [BorelSpace G] [FiniteDimensional ℝ V] [LocallyCompactSpace G] [SecondCountableTopology G] in
theorem slope_bound (H : Stratified e D i c) (k : ℝ≥0) (v : V) :
    ∃ B : ℝ, 0 < B ∧ ∀ g : G → ℝ, LipschitzWith k g →
      ∀ x, ‖slope e (i v) g x‖ ≤ B := by
  obtain ⟨r,l⟩ := path_lip H.horizontal 1 v
  have t : LipschitzWith r (fun s : ℝ => e.exp (s • i v)) := by
    have b : path H.horizontal 1 v = fun s => e.exp (s • i v) := by
      funext s
      change 1 * e.exp (i (s • v)) = _
      rw [one_mul,i.map_smul]
    rwa [← b]
  refine ⟨((k*r : ℝ≥0) : ℝ)+1,by positivity,fun g h x => ?_⟩
  have u : LipschitzWith r (fun s : ℝ => x * e.exp (s • i v)) :=
    LipschitzWith.of_dist_le_mul fun a b => by rw [dist_mul_left]; exact t.dist_le_mul a b
  exact (norm_deriv_le_of_lipschitz (h.comp u)).trans (le_add_of_nonneg_right zero_le_one)

omit [Group G] [MetricSpace G] [IsTopologicalGroup G] [BorelSpace G] [IsIsometricSMul G G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [IsHaarMeasure μ] in
theorem integral_dist {B : ℝ} (m : AEStronglyMeasurable f μ) (r : ∀ x, ‖f x‖ ≤ B)
    (ha : Integrable a μ) (hb : Integrable b μ) :
    dist (∫ x, a x * f x ∂μ) (∫ x, b x * f x ∂μ) ≤ B * ∫ x, ‖a x - b x‖ ∂μ := by
  have w := ae_of_all μ r
  rw [dist_eq_norm,← integral_sub (ha.mul_bdd m w) (hb.mul_bdd m w),← integral_const_mul]
  refine norm_integral_le_of_norm_le ((ha.sub hb).norm.const_mul _) ?_
  filter_upwards with x
  rw [← sub_mul,norm_mul,mul_comm B]
  exact mul_le_mul_of_nonneg_left (r x) (norm_nonneg _)

omit [MeasurableSpace G] [BorelSpace G] [IsIsometricSMul G G] [LocallyCompactSpace G] [FiniteDimensional ℝ V]
    [FiniteDimensional ℝ L] [SecondCountableTopology G] [IsHaarMeasure μ] in
theorem slope_out (he : x ∉ tsupport f) (e : ExpChart G L) (X : L) :
    slope e X f x = 0 := by
  have t : Tendsto (fun s : ℝ => x * e.exp (s • X)) (𝓝 0) (𝓝 x) := by
    simpa only [Pi.mul_apply,Function.comp_apply,id_eq,zero_smul,e.zero,mul_one] using!
      (continuous_const.mul (e.exp.continuous.comp
        (continuous_id.smul continuous_const)) : Continuous (fun s : ℝ => x * e.exp (s • X))).tendsto 0
  have k : Stratified.along e X f x =ᶠ[𝓝 0] fun _ => 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp he).comp_tendsto t
  rw [Stratified.slope,k.deriv_eq,deriv_const]

end QINilpotent.PaperII.Admissible
