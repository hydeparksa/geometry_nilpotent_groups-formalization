module

public import QINilpotent.PaperI.AuditMetric.Lower

/-! A linear bound along small exponentials is enough for the reverse comparison. The line law globalises the estimate and summing along a polygon finishes the proof. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Paths
open Module Set
open Geometry PaperII.Weak Metric Filter Topology Scaling
open scoped ContDiff Pointwise

variable {G L : Type*} [Group G] [MetricSpace G] [IsIsometricSMul G G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    (e : ExpChart G L)

theorem upper {B : ℝ} (hB : 0 < B) (h : ∀ᶠ v in 𝓝 0, dist 1 (e.exp v) ≤ B * ‖v‖) :
    ∀ x y, dist x y ≤ B * length e (x⁻¹*y) := by
  obtain ⟨δ,hδ,small⟩ := eventually_nhds_iff_ball.mp h
  have line (v : L) : dist 1 (e.exp v) ≤ B * ‖v‖ := by
    obtain ⟨n,hn⟩ := exists_nat_gt (‖v‖/δ)
    have hp : (0:ℝ) < n := (div_nonneg (norm_nonneg _) hδ.le).trans_lt hn
    have hu : (n:ℝ)⁻¹ • v ∈ ball (0:L) δ := by
      rw [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
        inv_mul_lt_iff₀ hp]
      exact (div_lt_iff₀ hδ).mp hn
    have h₁ := (dist_power _ n).trans (mul_le_mul_of_nonneg_left (small _ hu) hp.le)
    rw [e.nat_pow,smul_inv_smul₀ hp.ne',norm_smul,Real.norm_of_nonneg (by positivity)] at h₁
    exact h₁.trans (le_of_eq (by field_simp))
  have poly (g : G) (r : ℝ) (w : Polygon e LinearMap.id g r) : dist 1 g ≤ B * r := by
    induction w with
    | start => simp
    | @step g a wa v ih =>
      rw [LinearMap.id_apply,mul_add]
      exact (dist_triangle _ g _).trans (add_le_add ih (by
        simpa only [dist_mul_left,mul_one] using
          (show dist (g * 1) (g * e.exp v) ≤ _ by rw [dist_mul_left]; exact line v)))
  intro x y
  rw [← div_le_iff₀' hB,le_length]
  intro s hs
  rw [div_le_iff₀' hB]
  simpa only [← dist_mul_left x 1 (x⁻¹*y),mul_one,mul_inv_cancel_left] using poly _ _ hs

end QINilpotent.PaperI.Examples.Paths
