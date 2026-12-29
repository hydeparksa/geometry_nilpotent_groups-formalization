module

public import QINilpotent.PaperI.ThresholdSelection.Maximum

/-! Divergence of the sum of squares is preserved by selection. Only finite sums are interchanged. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set Filter Topology


namespace Threshold
namespace Selection

variable {ρ : ℝ} (pos : 0 < ρ) (lt : ρ < 1)
    {d : ℕ → ℝ} (small : ∀ i, 0 < d i ∧ d i ≤ 1)

include pos lt small

theorem diverges (div : ¬Summable (fun k => d k ^ 2)) :
    ¬Summable (fun i => kept ρ d i ^ 2) := by
  intro sm
  apply div
  choose index hi using dominates pos lt small
  let C := 2*(1-ρ)⁻¹
  have hc : 0 ≤ C := mul_nonneg (by norm_num) (inv_nonneg.mpr (sub_nonneg.mpr lt.le))
  refine summable_of_sum_le (c := (∑' i, kept ρ d i ^ 2)*C) (fun _ => sq_nonneg _) ?_
  intro s
  let t := s.image index
  calc
    _ ≤ ∑ k ∈ s, ∑ i ∈ t, kept ρ d i ^ 2 * decay ρ i k := by
      exact Finset.sum_le_sum fun k hk => (hi k).trans (Finset.single_le_sum
        (fun i _ => mul_nonneg (sq_nonneg _) (decay_pos pos i k).le)
        (Finset.mem_image_of_mem index hk))
    _ ≤ ∑ i ∈ t, kept ρ d i ^ 2 * C := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      simp_rw [decay_comm ρ i]
      exact kernel pos lt i s
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (sm.sum_le_tsum _ (fun _ _ => sq_nonneg _)) hc

end Selection

end Threshold

end QINilpotent.PaperI
