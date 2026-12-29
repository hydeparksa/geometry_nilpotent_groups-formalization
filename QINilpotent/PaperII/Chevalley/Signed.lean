module

public import QINilpotent.PaperII.Chevalley.Opposite

/-! A signed degree belongs to at most one open half. The two halves agree at zero. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra

variable {K ι L M N : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [LieRing M] [LieAlgebra K M] [LieRing N] [LieAlgebra K N]
    [DecidableEq ι] {A : Datum ι} {d e : ι → ℤ} {i j : ι} {x y : L}
namespace Chevalley
variable (s : Chevalley K A L)
variable [Fintype ι]

def signed (d : ι → ℤ) := s.half d ⊔ s.swap.half (-d)

theorem swap_half (d) : s.swap.swap.half d = s.half d := by
  by_cases e : d = 0
  · rw [e,half_zero,half_zero,swap_torus,swap_torus]
  rw [half,half,ite_eq_right e,ite_eq_right e]
  rfl

theorem swap_signed (d) : s.swap.signed (-d) = s.signed d := by
  rw [signed,signed,neg_neg,swap_half,sup_comm]

theorem half_le (d) : s.half d ≤ s.signed d := le_sup_left

theorem signed_positive (h : 0 ≤ d) : s.signed d = s.half d := by
  by_cases n : d = 0
  · rw [n,signed,neg_zero,half_zero,half_zero,swap_torus,sup_idem]
  have z : s.swap.half (-d) = ⊥ := by
    by_contra b
    exact n (le_antisymm (neg_nonneg.mp (s.swap.half_support b)) h)
  rw [signed,z,sup_bot_eq]

theorem signed_other (h : ¬ 0 ≤ d) : s.signed d = s.swap.half (-d) := by
  have z : s.half d = ⊥ := by
    by_contra b
    exact h (s.half_support b)
  rw [signed,z,bot_sup_eq]

theorem signed_cases (h : x ∈ s.signed d) :
    x ∈ s.half d ∨ x ∈ s.swap.half (-d) := by
  by_cases p : 0 ≤ d
  · rw [s.signed_positive p] at h; exact .inl h
  rw [s.signed_other p] at h; exact .inr h

theorem signed_weight (i : ι) (h : x ∈ s.signed d) :
    ⁅s.H i,x⁆ = (mark A i d : K) • x := by
  rcases s.signed_cases h with k|k
  · exact s.half_weight i k
  have t := s.swap.half_weight i k
  change ⁅-s.H i,x⁆ = _ at t
  rwa [neg_lie,mark_neg,Int.cast_neg,neg_smul,neg_inj] at t

theorem Y_signed (i : ι) (h : x ∈ s.signed d) :
    ⁅s.Y i,x⁆ ∈ s.signed (d - unit i) := by
  rcases s.signed_cases h with k|k
  · by_cases z : d = 0
    · subst d
      rw [s.half_zero,← s.swap_torus,← s.swap.half_zero] at k
      rw [zero_sub,← s.swap_signed,neg_neg]
      apply s.swap.half_le
      apply s.swap.piece_le_half
      rw [← add_zero (unit i)]
      exact s.swap.piece_half (letter_mem K _ _) k
    rw [half,ite_eq_right z] at k
    exact s.half_le _ (s.opposite i k)
  apply (show s.swap.half (-(d - unit i)) ≤ s.signed (d - unit i) from le_sup_right)
  rw [neg_sub,sub_eq_add_neg]
  exact s.swap.piece_le_half _ (s.swap.piece_half (letter_mem K _ _) k)

theorem X_signed (i : ι) (h : x ∈ s.signed d) :
    ⁅s.X i,x⁆ ∈ s.signed (d + unit i) := by
  rw [← s.swap_signed] at h ⊢
  rw [neg_add_rev,add_comm,← sub_eq_add_neg]
  exact s.swap.Y_signed i h

end Chevalley

end QINilpotent.PaperII.Serre
