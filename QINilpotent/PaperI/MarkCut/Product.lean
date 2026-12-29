module

public import QINilpotent.PaperI.MarkCut.Module

/-! The product identity in the inner second layer, before using equivariance. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {E L : Type u} {U V W Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] [AddCommGroup Z] [Module ℝ Z]
variable [FiniteDimensional ℝ U] (β : U →ₗ[ℝ] U →ₗ[ℝ] W)
variable {G : Type*} [Group G] {S : Action G E} [CompleteSpace E]
    [TopologicalSpace G] [IsTopologicalGroup G] [NormedAddCommGroup L]
    [NormedSpace ℝ L] {e : ExpChart G L} {P : ℕ → Space S}
variable [FiniteDimensional ℝ L] {R : Coeff e U} {M : Space S} {p : Values U E}
    {α : L →ₗ[ℝ] Values U E} (hS : S.Strong) (law : smoothLaw e)
    (h : R.rows.Closed S α) (hp : ∀ f, R.rows.Solves M α p f)

include law hS h hp

omit [FiniteDimensional ℝ U] in
theorem scalar_product (a b : L) (u v : Dual ℝ U) :
    ⟪p u,cut M (α (e.ad a b)) v⟫ - ⟪p u,push (R.r a) (cut M (α b)) v⟫ +
      ⟪p u,push (R.r b) (cut M (α a)) v⟫ =
      ⟪cut M (α b) u,cut M (α a) v⟫ - ⟪cut M (α a) u,cut M (α b) v⟫ -
      ⟪push (R.r b) p u,cut M (α a) v⟫ + ⟪push (R.r a) p u,cut M (α b) v⟫ := by
  have hh := Cuts.Rows.product hS law h hp a b u v
  simp only [R.on_row,map_neg,inner_neg_right,inner_neg_left] at hh
  simp only [← cut_push,cut_apply]
  rw [real_inner_comm (M.P (α a v)) (M.P (α b u)),
    real_inner_comm (M.P (α b v)) (M.P (α a u))]
  linarith

theorem pair_product (a b : L) :
    pair β p (cut M (α (e.ad a b))) - pair β p (push (R.r a) (cut M (α b))) +
      pair β p (push (R.r b) (cut M (α a))) =
      pair β (cut M (α b)) (cut M (α a)) - pair β (cut M (α a)) (cut M (α b)) -
      pair β (push (R.r b) p) (cut M (α a)) + pair β (push (R.r a) p) (cut M (α b)) := by
  simp only [pair_formula,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,
    ← sub_smul,← add_smul,scalar_product hS law h hp]

end QINilpotent.PaperI.Mark
