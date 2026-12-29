module

public import QINilpotent.PaperI.ThresholdSelection.Diverges

/-! The nearest selected scale dominates the contribution from its side. A single bound applies to every finite partial sum. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set Filter Topology


namespace Threshold
namespace Selection

variable {ρ : ℝ} (pos : 0 < ρ) (lt : ρ < 1)
    {d : ℕ → ℝ} (small : ∀ i, 0 < d i ∧ d i ≤ 1)
    (slow : ∀ i k, d i * decay ρ i k ^ 2 ≤ d k)

include pos lt small slow

theorem one_side (k : ℕ) (s : Finset ℕ) (side : (∀ i ∈ s, i ≤ k) ∨ (∀ i ∈ s, k ≤ i)) :
    ∑ j ∈ s, kept ρ d j * decay ρ j k ^ 2 ≤ d k * (2*(1-ρ)⁻¹) := by
  classical
  let t := s.filter (Chosen ρ d)
  by_cases hn : t.Nonempty
  · obtain ⟨i,hi,least⟩ := t.exists_min_image (fun j => gap j k) hn
    obtain ⟨his,hic⟩ := Finset.mem_filter.mp hi
    have le (j) (hj : j ∈ s) :
        kept ρ d j * decay ρ j k ^ 2 ≤ d k * decay ρ j i := by
      unfold kept
      split
      · next h =>
        have hg := least j (Finset.mem_filter.mpr ⟨hj,h⟩)
        have eq : gap j k = gap j i + gap i k := by
          unfold gap at hg ⊢
          rcases side with hl|hr
          · have := hl i his
            have := hl j hj
            omega
          have := hr i his
          have := hr j hj
          omega
        have prod : decay ρ j k = decay ρ j i * decay ρ i k := by
          rw [decay,eq,pow_add]
          rfl
        rw [prod,show d j * (decay ρ j i * decay ρ i k) ^ 2 =
          d j * decay ρ j i * decay ρ i k ^ 2 * decay ρ j i by ring]
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_right (hic j) (sq_nonneg _)).trans (slow i k))
          (decay_pos pos _ _).le
      rw [zero_mul]
      exact mul_nonneg (small k).1.le (decay_pos pos _ _).le
    apply (Finset.sum_le_sum le).trans
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (kernel pos lt i s) (small k).1.le
  have zero (i) (hi : i ∈ s) : kept ρ d i * decay ρ i k ^ 2 = 0 := by
    have hc : ¬Chosen ρ d i := fun h => hn ⟨i,Finset.mem_filter.mpr ⟨hi,h⟩⟩
    rw [kept,ite_eq_right hc,zero_mul]
  rw [Finset.sum_eq_zero zero]
  exact mul_nonneg (small k).1.le (mul_nonneg (by norm_num) (inv_nonneg.mpr (sub_nonneg.mpr lt.le)))

theorem upper (k : ℕ) (s : Finset ℕ) :
    ∑ j ∈ s, kept ρ d j * decay ρ j k ^ 2 ≤ d k * (4*(1-ρ)⁻¹) := by
  rw [← Finset.sum_filter_add_sum_filter_not s (· ≤ k)]
  refine (add_le_add (one_side pos lt small slow k _ (.inl fun _ h => (Finset.mem_filter.mp h).2))
    (one_side pos lt small slow k _ (.inr fun _ h => le_of_not_ge (Finset.mem_filter.mp h).2))).trans ?_
  exact le_of_eq (by ring)

end Selection

end Threshold

end QINilpotent.PaperI
