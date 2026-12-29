module

public import QINilpotent.PaperI.ChoiceBands.Projection

/-! Successive differences of the fixed exhaustion and their intersections with individual cuts. -/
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

theorem subcut (hM : Admissible e M) (le : N.W ≤ M.W) : Admissible e N := by
  refine ⟨le.trans hM.free,fun α h => ?_⟩
  obtain ⟨p,_,d⟩ := hM.solve α h
  refine ⟨N.P p,N.mem p,fun a => ?_⟩
  have he := (d a).proj N
  rwa [Threshold.nested le] at he

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompleteSpace E] in
theorem flip (h : M.W ≤ N.Wᗮ) : N.W ≤ M.Wᗮ :=
  N.W.le_orthogonal_orthogonal.trans (Submodule.orthogonal_le h)

noncomputable def band (j : ℕ) : Space S := (A.Q (j+1)).meet (A.Q j).perp

theorem below (j : ℕ) : (A.band j).W ≤ (A.Q (j+1)).W := inf_le_left

theorem above (j : ℕ) : (A.band j).W ≤ (A.Q j).Wᗮ := inf_le_right

theorem proj_band (j : ℕ) (x : E) : (A.band j).P x = (A.Q (j+1)).P x - (A.Q j).P x :=
  (A.Q (j+1)).proj_drop _ (A.mono (Nat.le_succ j)) x

theorem admissible (j : ℕ) : Admissible e (A.band j) :=
  subcut (A.common.cut _) (A.below _)

theorem central (j : ℕ) : Universal (A.band j) :=
  (A.universal _).meet (A.universal _).perp

theorem orthogonal (h : i ≠ j) : (A.band i).W ≤ (A.band j).Wᗮ := by
  have one {l k : ℕ} (h : l < k) : (A.band l).W ≤ (A.band k).Wᗮ :=
    (A.below l).trans ((A.mono (show l+1 ≤ k from h)).trans (flip (A.above k)))
  exact (lt_or_gt_of_ne h).elim one (fun h => flip (one h))

theorem proj_sum (M : Space S) (n : ℕ) (x : E) :
    ∑ i ∈ Finset.range n, ((A.band i).meet M).P x = ((A.Q n).meet M).P x := by
  simp_rw [fun i => projected_meet (A.central i) M,projected_meet (A.universal n) M,
    A.proj_band,← map_sum,Finset.sum_range_sub (fun k => (A.Q k).P x),A.start,empty_proj,sub_zero]

end Exhaustion

end QINilpotent.PaperI.Choices
