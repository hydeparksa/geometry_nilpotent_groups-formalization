module

public import QINilpotent.PaperI.MarkPiece.Bracket

/-! The image of the second layer in every quotient killing the third term. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

variable {H : Type*} [LieRing H] [LieAlgebra ℝ H] {N : LieIdeal ℝ H}
    {U : Type*} [AddCommGroup U] [Module ℝ U]
variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} (A : L →ₗ[ℝ] H)
variable {W : Type*} [AddCommGroup W] [Module ℝ W]
variable (T : Piece (second N) (third N) W)
    {B : Type*} [LieRing B] [LieAlgebra ℝ B] (q : H →ₗ⁅ℝ⁆ B)
    (hq : ∀ x ∈ third N, q x = 0)

noncomputable def into : W →ₗ[ℝ] B := q.toLinearMap.comp T.s

theorem into_apply (w : W) : into T q w = q (T.s w) := rfl

include hq

theorem into_proj (x : H) (hx : x ∈ second N) : into T q (T.p x) = q x :=
  T.descend q.toLinearMap hq x hx

theorem into_abelian (w v : W) : ⁅into T q w,into T q v⁆ = 0 := by
  rw [into_apply,into_apply,← q.map_lie]
  exact hq _ (LieSubmodule.lie_mem_lie (second_le N (T.mem w)) (T.mem v))

theorem into_action (a : L) (w : W) :
    into T q (T.act A a w) = ⁅q (A a),into T q w⁆ := by
  rw [T.act_apply,into_proj T q hq _ ((second N).lie_mem (T.mem _)),q.map_lie,into_apply]

end QINilpotent.PaperI.Mark
