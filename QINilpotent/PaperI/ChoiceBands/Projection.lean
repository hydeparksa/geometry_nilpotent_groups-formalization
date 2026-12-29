module

public import QINilpotent.PaperI.ChoiceFlag.Exhaustion

/-! Subcuts, intersections with central projections and orthogonal sums. -/
@[expose] public section
namespace QINilpotent.PaperI.Choices
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {G : Type*} [Group G] {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Action G E} [CompleteSpace E] {M N : Space S} {x y : E}

theorem projected_meet (h : Universal M) (N : Space S) (x : E) :
    (M.meet N).P x = N.P (M.P x) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact ⟨h N (M.mem x),N.mem _⟩
  intro y hy
  rw [inner_sub_left,N.symm,N.eq hy.2,M.symm,M.eq hy.1,sub_self]

noncomputable def plus (M N : Space S) :=
  Threshold.total (fun i : Bool => if i then N else M)

variable (orth : M.W ≤ N.Wᗮ)
include orth

theorem proj_plus (x : E) : (plus M N).P x = M.P x + N.P x := by
  have hh : N.W ≤ M.Wᗮ := N.W.le_orthogonal_orthogonal.trans (Submodule.orthogonal_le orth)
  rw [plus,Threshold.total_proj]
  · simp [add_comm]
  intro i j ne
  cases i <;> cases j <;> simp_all only [Bool.false_eq_true,↓reduceIte,ne_eq,not_true_eq_false]

theorem left_le : M.W ≤ (plus M N).W := by
  intro x hx
  have he := (plus M N).mem x
  rwa [proj_plus orth,M.eq hx,N.kill (orth hx),add_zero] at he

theorem right_le : N.W ≤ (plus M N).W := by
  intro x hx
  have hh : N.W ≤ M.Wᗮ := N.W.le_orthogonal_orthogonal.trans (Submodule.orthogonal_le orth)
  have he := (plus M N).mem x
  rwa [proj_plus orth,N.eq hx,M.kill (hh hx),zero_add] at he

theorem plus_le {R : Space S} (le : M.W ≤ R.W) (le' : N.W ≤ R.W) :
    (plus M N).W ≤ R.W := by
  intro x hx
  rw [← (plus M N).eq hx,proj_plus orth]
  exact R.W.add_mem (le (M.mem x)) (le' (N.mem x))

end QINilpotent.PaperI.Choices
