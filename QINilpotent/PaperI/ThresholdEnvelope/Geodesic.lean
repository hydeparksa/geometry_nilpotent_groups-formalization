module

public import QINilpotent.PaperI.ThresholdEnvelope.Regularise
public import QINilpotent.PaperI.CoarseMetric.Segments

/-! A subadditive metric bound by an increasing envelope automatically improves to its minorant, at a cost of two. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric


namespace Threshold
open Scaling
variable {w : ℝ → ℝ} {K : ℝ}
    {G : Type*} [Group G] [MetricSpace G] [IsIsometricSMul G G]

theorem regularised (u : Subdivision G) (hw : Increasing w) {cost : G → ℝ}
    (unit : cost 1 = 0) (subadd : ∀ g h : G, cost (g*h) ≤ cost g + cost h)
    (hk : 0 ≤ K) (bound : ∀ r : ℝ, 1 ≤ r → ∀ g, dist 1 g ≤ r → cost g ≤ K*w r)
    (r : ℝ) (hr : 1 ≤ r) (g : G) (hg : dist 1 g ≤ r) :
    cost g ≤ 2*K * minorant w r := by
  rcases hk.eq_or_lt with h|h
  · simpa only [← h,mul_zero,zero_mul] using bound r hr g hg
  have hp := zero_lt_one.trans_le hr
  rw [← div_le_iff₀' (by positivity : 0 < 2*K)]
  apply Increasing.le_minorant hr
  rintro t ⟨ht,tr⟩
  let n := ⌊r/t⌋₊+1
  have hp' := zero_lt_one.trans_le ht
  have hn : r/t < (n : ℝ) := by simpa [n] using Nat.lt_floor_add_one (r/t)
  have he := u.word 1 g hp' n (hg.trans_lt ((div_lt_iff₀ hp').mp hn))
  rw [inv_one,one_mul] at he
  have hb := ball_bound unit subadd (B := closedBall 1 t) (fun x hx =>
    bound t ht x (by rw [dist_comm]; exact mem_closedBall.mp hx)) n _ he
  have hn' : (n : ℝ) ≤ 2*(r/t) := by
    simp only [n,Nat.cast_succ]
    linarith [Nat.floor_le (div_nonneg hp.le hp'.le),(one_le_div hp').mpr tr]
  have hw' := hw.pos ht
  have lim := hb.trans (mul_le_mul_of_nonneg_left hn' (by positivity))
  rw [div_le_iff₀ hp,div_le_iff₀' (by positivity : 0 < 2*K)]
  exact lim.trans_eq (by ring)

end Threshold

end QINilpotent.PaperI
