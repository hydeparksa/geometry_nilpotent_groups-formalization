module

public import QINilpotent.PaperI.Residual.Fixed

/-! Families of linear growth for a length with polynomial moment bounds. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise

variable {G : Type*} [Group G] {w : G → ℝ≥0∞ → ℝ} (l : Length ⊤ w)

def Length.linear (l : Length ⊤ w) : Subgroup (ℝ → G) where
  carrier := {g | ∃ K : ℝ≥0∞ → ℝ, Allowance K ∧
    ∀ R : ℝ, 1 ≤ R → ∀ t : ℝ, |t| ≤ R → ∀ p : ℝ≥0∞, 2 ≤ p → p ≠ ∞ →
      w (g t) p ≤ K p * R}
  one_mem' := by
    refine ⟨_,Allowance.const 0 le_rfl,fun _ _ _ _ p hp ht => ?_⟩
    simp [l.one p hp ht]
  inv_mem' := by
    rintro g ⟨K,hK,hg⟩
    refine ⟨K,hK,fun R hr t ht p hp he => ?_⟩
    rw [Pi.inv_apply,l.inv (Subgroup.mem_top _) _ hp he]
    exact hg _ hr _ ht p hp he
  mul_mem' := by
    rintro g k ⟨K,hK,hg⟩ ⟨B,hB,hk⟩
    refine ⟨_,hK.add hB,fun R hr t ht p hp he => ?_⟩
    rw [add_mul]
    exact (l.mul (Subgroup.mem_top _) (Subgroup.mem_top _) _ hp he).trans
      (add_le_add (hg _ hr _ ht p hp he) (hk _ hr _ ht p hp he))

end QINilpotent.PaperI.Scaling
