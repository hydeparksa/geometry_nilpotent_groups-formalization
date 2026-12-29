module

public import QINilpotent.PaperI.EstimateShell.Extension

/-! Summing the two telescopes. The initial geometric series is local in
the scale index. The terminal series is a forward geometric convolution. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped SchwartzMap

open Scaling

namespace Heat

theorem differences {u b : ℕ → ℝ} {a : ℝ} (t : Tendsto u atTop (𝓝 a))
    (h : ∀ j, |u (j+1) - u j| ≤ b j) (s : Summable b) :
    |a - u 0| ≤ ∑' j, b j := by
  apply le_of_tendsto (t.sub_const (u 0)).abs
  refine Eventually.of_forall fun N => ?_
  rw [← Finset.sum_range_sub]
  exact ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ => h j)).trans
    (s.sum_le_tsum _ (fun j _ => (abs_nonneg _).trans (h j)))

noncomputable def charge (t r : ℝ) (B : ℕ → ℝ) (n : ℕ) :=
  (∑' j : ℕ, t^j) * |B n| + ∑' j, r^j * |B (n+j)|

theorem combine {u v B : ℕ → ℝ} {a k t r : ℝ} {n : ℕ}
    (hu : Tendsto u atTop (𝓝 a)) (hv : Tendsto v atTop (𝓝 0)) (eq : u 0 = v 0)
    (hu' : ∀ j, |u (j+1) - u j| ≤ k * (t^j * |B n|))
    (hv' : ∀ j, |v j - v (j+1)| ≤ k * (r^j * |B (n+j)|))
    (st : Summable (fun j : ℕ => t^j)) (sr : Summable (fun j => r^j * |B (n+j)|)) :
    |a| ≤ k * charge t r B n := by
  have x := differences hu hu' ((st.mul_right _).mul_left _)
  have y := differences hv (fun j => (abs_sub_comm _ _).le.trans (hv' j)) (sr.mul_left _)
  rw [tsum_mul_left,tsum_mul_right] at x
  rw [zero_sub,abs_neg,tsum_mul_left] at y
  rw [charge,mul_add]
  exact (by simpa only [sub_add_cancel] using abs_add_le (a - u 0) (u 0) :
    |a| ≤ |a-u 0| + |u 0|).trans (add_le_add x (by rwa [eq]))

theorem square_charge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : ℕ → Ω → ℝ} {t r : ℝ} (h : Square μ B)
    (hr : 0 ≤ r) (le : r < 1) :
    Square μ (fun n ω => charge t r (fun j => B j ω) n) :=
  (h.abs.scale (∑' j : ℕ, t^j)).add (h.geometric hr le)

end Heat

end QINilpotent.PaperI.Estimates
