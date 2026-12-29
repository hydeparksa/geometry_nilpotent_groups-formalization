module

public import QINilpotent.PaperI.MarkPiece.Action

/-! The equivariant bracket on the first two intrinsic layers. -/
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

abbrev second (N : LieIdeal ℝ H) := ⁅N,N⁆
abbrev third (N : LieIdeal ℝ H) := ⁅N,second N⁆

theorem second_le (N : LieIdeal ℝ H) : second N ≤ N := LieSubmodule.lie_le_right _ _
theorem third_le (N : LieIdeal ℝ H) : third N ≤ second N := LieSubmodule.lie_le_right _ _

variable (V : Piece N (second N) U) (T : Piece (second N) (third N) W)

noncomputable def beta : U →ₗ[ℝ] U →ₗ[ℝ] W :=
  (((bracket H).comp V.s).compl₂ V.s).compr₂ T.p

theorem beta_apply (u v : U) : beta V T u v = T.p ⁅V.s u,V.s v⁆ := rfl

theorem beta_skew (u v : U) : beta V T u v = -beta V T v u := by
  rw [beta_apply,beta_apply,← map_neg,lie_skew]

theorem beta_right (u : U) {y : H} (hy : y ∈ N) :
    beta V T u (V.p y) = T.p ⁅V.s u,y⁆ :=
  V.descend (T.p.comp (bracket H (V.s u)))
    (fun _ hz => T.kill _ (LieSubmodule.lie_mem_lie (V.mem u) hz)) y hy

theorem beta_proj {x y : H} (hx : x ∈ N) (hy : y ∈ N) :
    beta V T (V.p x) (V.p y) = T.p ⁅x,y⁆ := by
  rw [beta_right V T _ hy,← lie_skew,← lie_skew x y,map_neg,map_neg]
  exact congrArg Neg.neg (V.descend (T.p.comp (bracket H y))
    (fun _ hz => T.kill _ (LieSubmodule.lie_mem_lie hy hz)) x hx)

theorem beta_action (a : L) (u v : U) :
    T.act A a (beta V T u v) =
      beta V T (V.act A a u) v + beta V T u (V.act A a v) := by
  rw [V.act_apply,V.act_apply,beta_apply,T.act_proj A _ _ (LieSubmodule.lie_mem_lie (V.mem _) (V.mem _)),
    leibniz_lie,map_add,← beta_proj V T (N.lie_mem (V.mem u)) (V.mem v),
    ← beta_proj V T (V.mem u) (N.lie_mem (V.mem v)),V.inv,V.inv]

end QINilpotent.PaperI.Mark
