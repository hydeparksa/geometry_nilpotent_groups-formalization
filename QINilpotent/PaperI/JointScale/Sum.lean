module

public import QINilpotent.PaperI.JointScale.Basic

/-! The polynomial bound on finite sums gives a bound for the full sequence and forces each cost to vanish at infinity. -/
@[expose] public section
namespace QINilpotent.PaperI.OneThird
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Measure Areas

variable {A : ℕ → ℝ≥0∞ → ℝ} {p : ℝ≥0∞}

theorem ScaleCost.bound (h : ScaleCost A) :
    ∃ K : ℝ≥0∞ → ℝ, Allowance K ∧ ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ →
      Summable (fun n => A n p ^ p.toReal) ∧ (∑' n, A n p ^ p.toReal) ^ p.toReal⁻¹ ≤ K p := by
  obtain ⟨K,k,hk⟩ := h.cost
  refine ⟨K,k,fun p hp ht => ⟨h.summable hp ht,?_⟩⟩
  have he := (h.summable hp ht).tsum_le_of_sum_le (hk p hp ht)
  exact (Real.rpow_le_rpow (tsum_nonneg fun n => Real.rpow_nonneg (h.nonneg n p) _)
    he (by positivity : 0 ≤ p.toReal⁻¹)).trans_eq
    (Real.rpow_rpow_inv (k.nonneg p) (by linarith [two hp ht]))

theorem ScaleCost.limit (h : ScaleCost A) (hp : 2 ≤ p) (ht : p ≠ ∞) :
    Tendsto (fun n => A n p) atTop (𝓝 0) := by
  have he := (h.summable hp ht).tendsto_atTop_zero.rpow_const
    (Or.inr (by positivity : 0 ≤ p.toReal⁻¹))
  have ne : p.toReal ≠ 0 := by linarith [two hp ht]
  simpa only [Real.zero_rpow (inv_ne_zero ne),Real.rpow_rpow_inv (h.nonneg _ p) ne] using he

end QINilpotent.PaperI.OneThird
