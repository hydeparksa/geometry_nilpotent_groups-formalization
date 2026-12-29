module

public import QINilpotent.PaperI.EstimatePotential.Letters
public import QINilpotent.PaperI.EstimateWeight.Bounds

/-! Polynomial growth in the logarithmic coordinates follows from any
polynomial bound on a list. A single compact box and the second moment suffice. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped SchwartzMap

namespace Potential
open Transfer Areas Mark

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [FiniteDimensional ℝ L] (A : GradedScale e) {σ : DyadicLaw G}
    {q d : ℝ} {f : G → Hilbert μ}

theorem growth (hq : 1 < q) (scale : ∀ n : ℕ, σ.act n = A.hom (q^n))
    (h : BoxCost d (sample σ f)) :
    ∃ C : ℝ, ∃ b : ℕ, ∀ x, ‖f (e.exp x)‖ ≤ C * (1+‖x‖)^b := by
  obtain ⟨R,hR,low⟩ := A.lower
  obtain ⟨K,hK,b⟩ := h _ ((isCompact_closedBall (0 : L) R).image e.exp.continuous)
  obtain ⟨j,_,hj⟩ := exists_nat_pow_near (le_max_left 1 ((2:ℝ)^d)) hq
  have hp := zero_lt_one.trans hq
  refine ⟨K 2 * q^(j+1),j+1,fun x => ?_⟩
  obtain ⟨n,hn,hs⟩ := exists_nat_pow_near (by simp : 1 ≤ 1+‖x‖) hq
  let y := A.act (q^(n+1))⁻¹ x
  have eq : A.act (q^(n+1)) y = x := A.inverse (pow_pos hp _).ne' _
  have small : y ∈ closedBall (0 : L) R := by
    have le := low _ (one_le_pow₀ hq.le (n := n+1)) y
    rw [eq] at le
    rw [mem_closedBall,dist_zero_right]
    apply (mul_le_mul_iff_right₀ (pow_pos hp (n+1))).mp
    rw [mul_comm _ R]
    exact le.trans (mul_le_mul_of_nonneg_left (by linarith) (zero_le_one.trans hR))
  have bound := (b (n+1) _ (mem_image_of_mem e.exp small)).norm
  simp only [sample,scale,A.hom_exp,eq] at bound
  refine bound.trans ?_
  rw [mul_assoc (K 2),← mul_pow,← Real.rpow_natCast_mul (by norm_num),
    mul_comm ((n+1 : ℕ) : ℝ),Real.rpow_mul_natCast (by norm_num)]
  apply mul_le_mul_of_nonneg_left _ (hK.nonneg _)
  calc
    _ ≤ (q^(j+1))^(n+1) :=
      pow_le_pow_left₀ (by positivity) ((le_max_right _ _).trans hj.le) _
    _ = (q * q^n)^(j+1) := by rw [← pow_succ',← pow_mul,Nat.mul_comm,pow_mul]
    _ ≤ _ := pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hn hp.le) _

end Potential

end QINilpotent.PaperI.Estimates
