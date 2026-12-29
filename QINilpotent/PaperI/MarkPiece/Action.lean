module

public import QINilpotent.PaperI.MarkPiece.Piece

/-! The adjoint action on each piece, with nilpotence descended from the ambient Lie algebra. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

variable {H : Type*} [LieRing H] [LieAlgebra ℝ H] {N J : LieIdeal ℝ H}
    {U : Type*} [AddCommGroup U] [Module ℝ U]
variable {G L : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L} (A : L →ₗ[ℝ] H)

namespace Piece
variable (P : Piece N J U)

noncomputable def act : L →ₗ[ℝ] Module.End ℝ U :=
  (((bracket H).comp A).compl₂ P.s).compr₂ P.p

theorem act_apply (a : L) (v : U) : P.act A a v = P.p ⁅A a,P.s v⁆ := rfl

theorem act_proj (a : L) (x : H) (hx : x ∈ N) : P.act A a (P.p x) = P.p ⁅A a,x⁆ :=
  P.descend (P.p.comp (bracket H (A a))) (fun _ hz => P.kill _ (J.lie_mem hz)) _ hx

variable [LieModule.IsNilpotent H H]

theorem act_nil (a : L) : IsNilpotent (P.act A a) := by
  let T := LieModule.toEnd ℝ H H (A a)
  obtain ⟨n,hn⟩ : IsNilpotent T := LieModule.isNilpotent_toEnd_of_isNilpotent ℝ H H (A a)
  have he (m : ℕ) (x : H) (hx : x ∈ N) : (P.act A a ^ m) (P.p x) = P.p ((T ^ m) x) := by
    induction m generalizing x with
    | zero => rw [pow_zero,pow_zero]; rfl
    | succ m ih =>
      rw [pow_succ,pow_succ T,mul_apply_eq_comp,mul_apply_eq_comp,P.act_proj A a x hx]
      exact ih _ (N.lie_mem hx)
  refine ⟨n,LinearMap.ext fun v => ?_⟩
  have hh := he n _ (P.mem v)
  rw [P.inv,hn,LinearMap.zero_apply,map_zero] at hh
  exact hh

noncomputable def coeff
    (curv : ∀ a b, A (e.ad a b) - ⁅A a,A b⁆ ∈ J) : Coeff e U where
  r := P.act A
  nil := P.act_nil A
  lie a b v := by
    have hh := P.kill _ (J.lie_mem (x := P.s v) (curv a b))
    rw [← lie_skew _ (_ - _),sub_lie,map_neg,neg_eq_zero,map_sub,sub_eq_zero] at hh
    rw [act_apply A P b,act_proj A P _ _ (N.lie_mem (P.mem v)),leibniz_lie,map_add,
      act_apply A P (e.ad a b),hh,act_apply A P a,act_proj A P _ _ (N.lie_mem (P.mem v))]

end Piece

end QINilpotent.PaperI.Mark
