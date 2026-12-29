module

public import QINilpotent.PaperII.RowCriterion.Parameter

/-! Reassemble the horizontal coordinate by orthogonal summation.
The lower rows do not affect the top projection. -/
@[expose] public section
namespace QINilpotent.PaperII.RowCriterion
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Weak Stratified Forms
open scoped ContDiff
open QINilpotent.PaperII.Admissible ChartPolynomial Fibres Moments Separation

variable {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [AddCommGroup W] [Module ℝ W]
    {J : Subgroup (E ≃ₗ[ℝ] E)} {T : Submodule ℝ (E →L[ℝ] E)}
    {d : Loss.System J T W} {a b : d.indices}

open Roots

theorem top (d : Loss.System J T W) (x : d.row 0) : proj d 0 x.val = x :=
  Subtype.ext (Submodule.starProjection_eq_self_iff.mpr x.property)

theorem off (d : Loss.System J T W) {w z : W} (n : w ≠ z) (x : d.row w) :
    proj d z x.val = 0 :=
  Subtype.ext ((Submodule.starProjection_apply_eq_zero_iff _).mpr (d.orthogonal n x.property))

theorem reconstruct (d : Loss.System J T W) (x : E) :
    (proj d 0 x).val + ∑ a : d.indices, (proj d a.val x).val = x := by
  classical
  have t (y : E) (w : W) (m : y ∈ d.row w) (k : w = 0 ∨ w ∈ d.indices) :
      (d.row 0).starProjection y + ∑ a : d.indices, (d.row a.val).starProjection y = y := by
    rcases k with rfl|a
    · rw [Submodule.starProjection_eq_self_iff.mpr m,Finset.sum_eq_zero,add_zero]
      exact fun a _ => (Submodule.starProjection_apply_eq_zero_iff _).mpr
        (d.orthogonal (d.index.mp a.property).1.symm m)
    · rw [(Submodule.starProjection_apply_eq_zero_iff _).mpr (d.orthogonal (d.index.mp a).1 m),
        zero_add,Finset.sum_eq_single_of_mem ⟨w,a⟩ (Finset.mem_univ _)]
      · exact Submodule.starProjection_eq_self_iff.mpr m
      intro b _ h
      exact (Submodule.starProjection_apply_eq_zero_iff _).mpr
        (d.orthogonal (fun e => h (Subtype.ext e.symm)) m)
  change (d.row 0).starProjection x + ∑ a : d.indices, (d.row a.val).starProjection x = x
  induction x using d.torus.toCommuting.weight_induction with
  | zero => simp
  | add y z u v => rw [map_add]; simp only [map_add,Finset.sum_add_distrib]; rw [add_add_add_comm,u,v]
  | mem μ y m =>
    by_cases h : y = 0
    · simp [h]
    apply t y _ (d.enter (ν := μ) rfl m)
    exact or_iff_not_imp_left.mpr fun n => d.index.mpr ⟨n,μ,mem_weights.mpr ⟨y,m,h⟩,rfl⟩

end QINilpotent.PaperII.RowCriterion
