module

public import QINilpotent.PaperI.ChoiceBands.Local

/-! At a fixed cut the series of scalar observations is absolutely convergent by orthogonality. -/
@[expose] public section
namespace QINilpotent.PaperI.Choices
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {G : Type*} [Group G] {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E} [CompleteSpace E] {M N : Space S} {x y : E}
variable [TopologicalSpace G] {L : Type u} [NormedAddCommGroup L] [NormedSpace ℝ L]
    {e : ExpChart G L} {Y : L} {hS : S.Strong}
variable [IsTopologicalGroup G]
namespace Exhaustion
variable (A : Exhaustion e S) {i j : ℕ}
variable {f : Space S → ℝ}

theorem energy (M : Space S) (x : E) :
    Summable fun i => ⟪((A.band i).meet M).P x,x⟫ := by
  have eq (R : Space S) : ⟪R.P x,x⟫ = ‖R.P x‖^2 := by
    conv => lhs; lhs; rw [← R.eq (R.mem x)]
    rw [R.symm,real_inner_self_eq_norm_sq]
  apply summable_of_sum_range_le (c := ‖x‖^2)
  · intro j
    rw [eq]
    exact sq_nonneg _
  intro n
  rw [← sum_inner,A.proj_sum,eq]
  exact pow_le_pow_left₀ (norm_nonneg _) (Threshold.proj_norm _ _) _

theorem polar (M : Space S) (x y : E) :
    Summable fun i => ⟪((A.band i).meet M).P x,y⟫ := by
  refine (((A.energy M (x+y)).sub (A.energy M (x-y))).mul_left (1/4:ℝ)).congr ?_
  intro i
  let R := (A.band i).meet M
  change 1/4 * (⟪R.P (x+y),x+y⟫ - ⟪R.P (x-y),x-y⟫) = ⟪R.P x,y⟫
  simp only [map_add,map_sub,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right]
  rw [real_inner_comm x (R.P y),← R.symm]
  ring

theorem form_summable (M : Space S) (h : f ∈ forms S) :
    Summable fun i => f ((A.band i).meet M) := by
  induction h using Submodule.span_induction with
  | mem g h => obtain ⟨x,y,rfl⟩ := h; exact A.polar M x y
  | zero => exact summable_zero
  | add _ _ _ _ ha hb => exact ha.add hb
  | smul a _ _ hh => exact hh.mul_left a

end Exhaustion

end QINilpotent.PaperI.Choices
