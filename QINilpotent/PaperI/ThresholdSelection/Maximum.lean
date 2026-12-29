module

public import QINilpotent.PaperI.ThresholdSelection.Kernel

/-! A maximum of the weighted sequence is attained at a selected scale. The proof uses only the triangle inequality. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set Filter Topology


namespace Threshold
namespace Selection

variable {ρ : ℝ} (pos : 0 < ρ) (lt : ρ < 1)
    {d : ℕ → ℝ} (small : ∀ i, 0 < d i ∧ d i ≤ 1)

def Chosen (ρ : ℝ) (d : ℕ → ℝ) (i : ℕ) := ∀ j, d j * decay ρ j i ≤ d i

noncomputable def kept (ρ : ℝ) (d : ℕ → ℝ) (i : ℕ) : ℝ := by
  classical
  exact if Chosen ρ d i then d i else 0

include small

theorem kept_bounds (ρ : ℝ) (i : ℕ) : 0 ≤ kept ρ d i ∧ kept ρ d i ≤ 1 := by
  unfold kept
  split
  · exact ⟨(small i).1.le,(small i).2⟩
  simp

include pos lt

theorem maximum (k : ℕ) : ∃ i : ℕ,
    d k ≤ d i * decay ρ i k ∧ ∀ j, d j * decay ρ j k ≤ d i * decay ρ i k := by
  have sm : Summable (fun i => decay ρ i k) :=
    summable_of_sum_le (fun i => (decay_pos pos i k).le) (kernel pos lt k)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (sm.tendsto_atTop_zero.eventually
    (gt_mem_nhds (small k).1))
  let s := Finset.range (N+k+1)
  have hk : k ∈ s := Finset.mem_range.mpr (by omega)
  obtain ⟨i,_,hi⟩ := s.exists_max_image (fun j => d j * decay ρ j k) ⟨_,hk⟩
  have h := hi k hk
  rw [decay_self,mul_one] at h
  refine ⟨i,h,fun j => ?_⟩
  by_cases hj : j ∈ s
  · exact hi j hj
  have hj' : ¬ j < N+k+1 := fun hh => hj (Finset.mem_range.mpr hh)
  exact (mul_le_of_le_one_left (decay_pos pos j k).le (small j).2).trans
    ((hN j (by omega)).le.trans h)

theorem dominates (k : ℕ) :
    ∃ i, d k ^ 2 ≤ kept ρ d i ^ 2 * decay ρ i k := by
  obtain ⟨i,h,hi⟩ := maximum pos lt small k
  have chosen : Chosen ρ d i := by
    intro j
    apply le_of_mul_le_mul_right _ (decay_pos pos i k)
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (kernel_triangle pos lt j i k) (small j).1.le).trans (hi j)
  refine ⟨i,?_⟩
  rw [kept,ite_eq_left chosen]
  refine (pow_le_pow_left₀ (small k).1.le h 2).trans ?_
  rw [mul_pow]
  rw [sq (decay _ _ _)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (decay_pos pos i k).le (decay_one pos lt i k)) (sq_nonneg _)

end Selection

end Threshold

end QINilpotent.PaperI
