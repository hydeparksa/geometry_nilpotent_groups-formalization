module

public import QINilpotent.PaperII.Rows.Constant
public import QINilpotent.PaperII.Mean.Mollifier
public import QINilpotent.Common.Profile
public import QINilpotent.PaperII.Contact.Velocity

/-! For a real-valued function on the group, averaging left
translations preserves the Lipschitz bound and approximates every
value as the support shrinks to the identity. -/
@[expose] public section
namespace QINilpotent.PaperII.Leaf
open Module Filter Topology Set Metric MeasureTheory NNReal
open MeasureTheory.Measure (IsAddHaarMeasure)
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    {H : Stratified e D i c} [FiniteDimensional ℝ L]
    [MeasurableSpace G] [BorelSpace G] {ν : Measure G} [Measure.IsHaarMeasure ν]
    {q : G → ℝ} {k : ℝ≥0}
open Weak

noncomputable def leftAvg (φ : Mollifier e ν) (q : G → ℝ) (x : G) :=
  ∫ y, φ.test.val y * q (y*x) ∂ν

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] in
theorem average_distance (φ : Mollifier e ν) {a b : G → ℝ} (ha : Continuous a)
    (hb : Continuous b) {R : ℝ} (h : ∀ y ∈ tsupport φ.test.val, dist (a y) (b y) ≤ R) :
    dist (∫ y, φ.test.val y * a y ∂ν) (∫ y, φ.test.val y * b y ∂ν) ≤ R := by
  rw [dist_eq_norm,← integral_sub (Weak.test_integrable ν φ.test ha) (Weak.test_integrable ν φ.test hb)]
  have t := (test_cont φ.test).integrable_of_hasCompactSupport (μ := ν) (test_compact φ.test)
  refine (norm_integral_le_of_norm_le (t.mul_const R) ?_).trans ?_
  · filter_upwards with y
    by_cases m : y ∈ tsupport φ.test.val
    · rw [← mul_sub,norm_mul,Real.norm_eq_abs,abs_of_nonneg (φ.nonneg y)]
      exact mul_le_mul_of_nonneg_left (by rw [← dist_eq_norm]; exact h y m) (φ.nonneg y)
    rw [image_eq_zero_of_notMem_tsupport m]
    simp
  rw [integral_mul_const,φ.mass,one_mul]

omit [FiniteDimensional ℝ L] in
theorem leftAvg_lip [IsIsometricSMul G G] (φ : Mollifier e ν) (hq : LipschitzWith k q) :
    LipschitzWith k (leftAvg φ q) := by
  refine LipschitzWith.of_dist_le_mul fun x y => average_distance φ
    (hq.continuous.comp (continuous_id.mul continuous_const))
    (hq.continuous.comp (continuous_id.mul continuous_const)) ?_
  intro z _
  simpa only [dist_mul_left] using! hq.dist_le_mul (z*x) (z*y)

omit [FiniteDimensional ℝ L] in
theorem leftAvg_limit {φ : ℕ → Mollifier e ν}
    (hs : ∀ U ∈ 𝓝 (1:G), ∀ᶠ n in atTop, tsupport (φ n).test.val ⊆ U)
    (hq : Continuous q) (x : G) :
    Tendsto (fun n => leftAvg (φ n) q x) atTop (𝓝 (q x)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have h : Continuous (fun y => q (y*x)) := hq.comp (continuous_id.mul continuous_const)
  have t : {y | dist (q (y*x)) (q x) < ε/2} ∈ 𝓝 (1:G) :=
    (h.dist continuous_const).continuousAt.eventually (gt_mem_nhds (by simpa using half_pos he))
  filter_upwards [hs _ t] with n hn
  have b := average_distance (φ n) h (continuous_const (y := q x))
    (R := ε/2) (fun y hy => le_of_lt (hn hy))
  rw [integral_mul_const,(φ n).mass,one_mul] at b
  exact b.trans_lt (half_lt_self he)

end QINilpotent.PaperII.Leaf
