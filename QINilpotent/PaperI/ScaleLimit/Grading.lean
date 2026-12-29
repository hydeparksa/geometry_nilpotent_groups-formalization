module

public import QINilpotent.PaperI.ScaleLimit.Doubling

/-! Preservation of every layer and all dilations. The horizontal restriction is the prescribed mean. -/
@[expose] public section
namespace QINilpotent.PaperI.Scaling
open Module Set
open Filter Topology MeasureTheory
open scoped ENNReal Pointwise

variable {Ω G H M : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Group G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [NormedAddCommGroup M] [NormedSpace ℝ M] {d : ExpChart H M}

variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L]
    [TopologicalSpace G] [IsTopologicalGroup G] {e : ExpChart G L}
    {m : ℕ} {D : CentralFiltration d m}
    [FiniteDimensional ℝ M] [IsProbabilityMeasure μ]

namespace Cocycle
variable (F : Cocycle μ G d) {c : ℕ} {C : CentralFiltration e c}
    (P : Split C) (Q : Split D)
variable [FiniteDimensional ℝ L]
variable {F P Q} {Φ : L → M} (s : F.Limit P Q Φ)
namespace Limit
include s

theorem projected (i : ℕ) (x : L) : Q.pr i (Φ (P.pr i x)) = Φ (P.pr i x) := by
  apply Q.ext
  intro j _
  by_cases h : i = j
  · rw [← h,Q.pr_pr]
  · rw [Q.pr_ne (Ne.symm h),s.off_diagonal i j h x]

theorem blocks (i : ℕ) (x : L) : Q.pr i (Φ x) = Φ (P.pr i x) := by
  by_cases hi : i < c
  · conv_lhs => rw [← s.linear_apply,← P.sum x,map_sum,map_sum]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
    · exact s.projected i x
    · exact fun j _ h => s.off_diagonal j i h x
  · rw [P.pr_stop (le_of_not_gt hi),s.zero]
    conv_lhs => rw [← s.linear_apply,← P.sum x,map_sum,map_sum]
    exact Finset.sum_eq_zero fun j hj => s.off_diagonal j i
      (ne_of_lt ((Finset.mem_range.mp hj).trans_le (le_of_not_gt hi))) x

theorem homogeneous (t : ℝ) (x : L) : Φ (P.dil t x) = Q.dil t (Φ x) := by
  apply Q.ext
  intro i _
  rw [s.blocks,P.pr_dil,Q.pr_dil,s.blocks,← s.linear_apply,map_smul,s.linear_apply]

theorem horizontal (A : L →ₗ[ℝ] M) (b : F.LocallyBounded) (h : F.Sublinear Q e A)
    (x : L) : Φ (P.pr 0 x) = A (P.pr 0 x) := by
  apply (s.fixed (P.pr 0 x)).unique
  have hh := (F.ray_limit Q e A b h (P.pr 0 x)).comp
    (u := fun n => (n,P.pr 0 x)) (tendsto_id.prodMk tendsto_const_nhds)
  apply hh.congr
  exact Eventually.of_forall fun _ => EventuallyEq.of_eq (F.scaled_ray P Q _ _).symm

end Limit
end Cocycle

end QINilpotent.PaperI.Scaling
