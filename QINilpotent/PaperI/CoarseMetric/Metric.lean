module

public import QINilpotent.PaperI.CoarseMetric.ClosedBalls

/-! Translation of the manuscript's metric quasi-isometry inequalities to word balls, with a common constant. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology MeasureTheory Metric
open scoped ENNReal Pointwise

variable {G : Type*} [Group G] [MetricSpace G] [IsIsometricSMul G G]
    {H : Type*} [Group H] [MetricSpace H] [IsIsometricSMul H H]
    {L c : ℝ} {K : ℕ} {f : G → H}

structure QuasiIsometry (L c : ℝ) (f : G → H) : Prop where
  factor : 1 ≤ L
  error : 0 ≤ c
  upper : ∀ x y, dist (f x) (f y) ≤ L * dist x y + c
  lower : ∀ x y, L⁻¹ * dist x y - c ≤ dist (f x) (f y)
  dense : ∀ z, ∃ x, dist z (f x) ≤ c

namespace QuasiIsometry

omit [Group G] [Group H] [IsIsometricSMul G G] [IsIsometricSMul H H] in
theorem reverse (h : QuasiIsometry L c f) (x y : G) :
    dist x y ≤ L * dist (f x) (f y) + L*c := by
  rw [← mul_add,← inv_mul_le_iff₀ (one_pos.trans_le h.factor)]
  linarith [h.lower x y]

theorem words (h : QuasiIsometry L c f) (based : f 1 = 1)
    (u : Subdivision G) (v : Subdivision H) (hK : L + c + L*c < K) :
    WordQI (unitBall G) (unitBall H) K f := by
  have lp : 0 ≤ L := zero_le_one.trans h.factor
  have lc := mul_nonneg lp h.error
  have lk : L ≤ K := by linarith [h.error]
  refine ⟨based,fun x y n a => v.unit ?_,fun x y n a => u.unit ?_,fun z => ?_⟩
  · rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
    have b := mul_le_mul lk (unit_dist a) dist_nonneg (Nat.cast_nonneg K)
    linarith [h.upper x y]
  · rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
    have b := mul_le_mul lk (unit_dist a) dist_nonneg (Nat.cast_nonneg K)
    linarith [h.reverse x y,h.error]
  · obtain ⟨x,hx⟩ := h.dense z
    exact ⟨x,v.unit (by linarith)⟩

end QuasiIsometry

end QINilpotent.PaperI.Scaling
