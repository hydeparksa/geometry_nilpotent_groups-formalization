module

public import QINilpotent.PaperII.SerreQuotient.Conclusion

/-! Translation from the ordinary simple roots, their labels on the highest weight and the additional row to the Euclidean data of split:root. -/
@[expose] public section
namespace QINilpotent.PaperII.Serre
open Module Set LieAlgebra
open LieAlgebra.SemiDirectSum

variable {K ι V : Type*} [Field K] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [DecidableEq ι]  {o i j : ι} {d e : ι → ℤ} {A : Datum ι}
open scoped RealInnerProductSpace
namespace Realisation

noncomputable def ofWeights (A : Datum ι) (o : ι) (μ : V) (α : Node o → V) (a : ℝ)
    (pa : 0 < a) (ca : ‖μ‖ ^ 2 ≤ a) (n : ∀ i, α i ≠ 0)
    (old : ∀ i j, 2 * ⟪α i,α j⟫ = ‖α i‖ ^ 2 * ((A.base o).entry i j : ℝ))
    (labels : ∀ i, 2 * ⟪α i,μ⟫ = ‖α i‖ ^ 2 * (A.bond i.val o : ℝ))
    (row : ∀ i, 2 * ⟪μ,α i⟫ = a * (A.bond o i.val : ℝ)) : Realisation V A o where
  beta i := if h : i = o then μ else -α ⟨i,h⟩
  cost := a - ‖μ‖ ^ 2
  nonneg := sub_nonneg.mpr ca
  length i := if h : i = o then a else ‖α ⟨i,h⟩‖ ^ 2
  positive i := by
    split
    · exact pa
    exact pow_pos (norm_pos_iff.mpr (n _)) _
  cartan i j := by
    by_cases b : i = o
    · subst i
      by_cases c : j = o
      · subst j
        simp [Datum.entry]
        ring
      simp [Datum.entry,c,Ne.symm c]
      linarith [row ⟨j,c⟩]
    by_cases c : j = o
    · subst j
      simp [Datum.entry,b,Ne.symm b]
      linarith [labels ⟨i,b⟩]
    have t := old ⟨i,b⟩ ⟨j,c⟩
    rw [entry_base] at t
    simpa [b,c,Ne.symm b,Ne.symm c] using t

end Realisation

end QINilpotent.PaperII.Serre
