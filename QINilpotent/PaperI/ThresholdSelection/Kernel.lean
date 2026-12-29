module

public import QINilpotent.PaperI.ThresholdEnvelope.Theorem

/-! Two-sided estimates on the geometric kernel. Finite sums are enough for both parts of the selection lemma. -/
@[expose] public section
namespace QINilpotent.PaperI
open Set Filter Topology


namespace Threshold
namespace Selection

variable {ρ : ℝ} (pos : 0 < ρ) (lt : ρ < 1)
    {d : ℕ → ℝ} (small : ∀ i, 0 < d i ∧ d i ≤ 1)

def gap (i k : ℕ) := (i - k) + (k - i)

theorem gap_comm (i k : ℕ) : gap i k = gap k i := add_comm _ _

noncomputable def decay (ρ : ℝ) (i k : ℕ) := ρ ^ gap i k

@[simp] theorem decay_self (ρ : ℝ) (k : ℕ) : decay ρ k k = 1 := by simp [decay,gap]

theorem decay_comm (ρ : ℝ) (i k : ℕ) : decay ρ i k = decay ρ k i := by
  rw [decay,decay,gap_comm]

include pos
theorem decay_pos (i k : ℕ) : 0 < decay ρ i k := pow_pos pos _
include lt

theorem decay_one (i k : ℕ) : decay ρ i k ≤ 1 := pow_le_one₀ pos.le lt.le

theorem kernel_triangle (i j k : ℕ) :
    decay ρ i j * decay ρ j k ≤ decay ρ i k := by
  rw [decay,decay,decay,← pow_add]
  exact pow_le_pow_of_le_one pos.le lt.le (by unfold gap; omega)

theorem half (k : ℕ) (s : Finset ℕ) (side : (∀ i ∈ s, i ≤ k) ∨ (∀ i ∈ s, k ≤ i)) :
    ∑ i ∈ s, decay ρ i k ≤ (1-ρ)⁻¹ := by
  let f (i) := gap i k
  have inj : Set.InjOn f s := by
    intro i hi j hj eq
    change i ∈ s at hi
    change j ∈ s at hj
    unfold f gap at eq
    rcases side with h|h <;> have := h i hi <;> have := h j hj <;> omega
  have hh := (summable_geometric_of_lt_one pos.le lt).sum_le_tsum (s.image f)
    (fun _ _ => by positivity)
  rwa [Finset.sum_image inj,tsum_geometric_of_lt_one pos.le lt] at hh

theorem kernel (k : ℕ) (s : Finset ℕ) :
    ∑ i ∈ s, decay ρ i k ≤ 2*(1-ρ)⁻¹ := by
  rw [← Finset.sum_filter_add_sum_filter_not s (· ≤ k),two_mul]
  exact add_le_add (half pos lt _ _ (.inl fun _ h => (Finset.mem_filter.mp h).2))
    (half pos lt _ _ (.inr fun _ h => le_of_not_ge (Finset.mem_filter.mp h).2))

end Selection

end Threshold

end QINilpotent.PaperI
