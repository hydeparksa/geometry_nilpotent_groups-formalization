module

public import QINilpotent.PaperI.MarkPair.Limits

/-! The nilpotent action on values and its contragredient on scalar rows. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology PaperII.Weak
open scoped RealInnerProductSpace

variable {G L U : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [AddCommGroup U] [Module ℝ U]

structure Coeff (e : ExpChart G L) (U : Type*) [AddCommGroup U] [Module ℝ U] where
  r : L →ₗ[ℝ] Module.End ℝ U
  lie : ∀ a b v, r a (r b v) = r (e.ad a b) v + r b (r a v)
  nil : ∀ a, IsNilpotent (r a)

namespace Coeff
variable (R : Coeff e U)

theorem dual_nil (a : L) : IsNilpotent (R.r a).dualMap := by
  obtain ⟨n,hn⟩ := R.nil a
  have hh (m : ℕ) (f : Dual ℝ U) (x : U) :
      ((R.r a).dualMap ^ m) f x = f ((R.r a ^ m) x) := by
    induction m generalizing x with
    | zero => rw [pow_zero,pow_zero]; rfl
    | succ m ih =>
      rw [pow_succ',pow_succ (R.r a)]
      exact ih (R.r a x)
  refine ⟨n,LinearMap.ext fun f => LinearMap.ext fun x => ?_⟩
  rw [hh,hn]
  exact map_zero f

noncomputable def rows : Rows e (Dual ℝ U) where
  s := {
    toFun a := -(R.r a).dualMap
    map_add' a b := by
      ext f v
      simp [add_comm]
    map_smul' t a := by
      ext f v
      simp [map_smul] }
  lie a b f := by
    apply LinearMap.ext
    intro x
    change - -f (R.r b (R.r a x)) = -f (R.r (e.ad a b) x) + - -f (R.r a (R.r b x))
    rw [R.lie a b,map_add]
    abel
  nil a := by
    change IsNilpotent (-(R.r a).dualMap)
    exact IsNilpotent.neg (R := Module.End ℝ (Dual ℝ U)) (x := (R.r a).dualMap) (R.dual_nil a)

theorem row (a : L) (f : Dual ℝ U) : R.rows.s a f = -f.comp (R.r a) := by ext; rfl

theorem on_row {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : Values U E) (a : L) (f : Dual ℝ U) :
    p (R.rows.s a f) = -push (R.r a) p f := by rw [row,map_neg,push_apply]

end Coeff

end QINilpotent.PaperI.Mark
