module

public import QINilpotent.PaperI.CycleNormal.Diagonal

/-! The shear in §16 follows from Jacobi and centrality, one normal coordinate at a time. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

variable {H : Type*} [LieRing H] [LieAlgebra ℝ H] {N : LieIdeal ℝ H}
    {U : Type*} [AddCommGroup U] [Module ℝ U] {V : Piece N (second N) U}
    {f : Dual ℝ H} {n : ℕ}
variable {L : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] (A : L →ₗ[ℝ] H)
namespace Diagonal
variable (D : Diagonal V f n) (hc : Central N)
    (reg : ∀ i a v, D.x i (V.act A a v) = 0)

include reg in
theorem reg_proj (i : Fin n) (a : L) {x : H} (hx : x ∈ N) :
    D.x i (V.p ⁅A a,x⁆) = 0 := by rw [← V.act_proj A a x hx,reg]

include hc reg in
theorem row_invariant (i : Fin n) (a : L) {x y : H} (hx : x ∈ N) (hy : y ∈ N) :
    D.row i ⁅⁅A a,x⁆,y⁆ + D.row i ⁅x,⁅A a,y⁆⁆ = 0 := by
  have he := hc (A a) _ (LieSubmodule.lie_mem_lie (V.mem (D.u i)) (LieSubmodule.lie_mem_lie hx hy))
  rw [← map_add,← leibniz_lie,row,LinearMap.comp_apply,bracket_apply,
    ← sub_eq_of_eq_add' (leibniz_lie (A a) (V.s (D.u i)) ⁅x,y⁆),he,zero_sub,map_neg,
    D.expand _ (N.lie_mem (V.mem _)) _ hx _ hy]
  simp only [D.reg_proj A reg _ a (V.mem _),zero_mul,Finset.sum_const_zero,neg_zero]

noncomputable def shear (i : Fin n) : Dual ℝ L :=
  (D.y i).comp ((V.act A).flip (D.u i))

include hc reg in
theorem shear_apply (i : Fin n) (a : L) (v : U) :
    D.y i (V.act A a v) = D.shear A i a * D.x i v := by
  have he := D.row_invariant A hc reg i a (V.mem (D.u i)) (V.mem v)
  rw [D.row_eval _ (N.lie_mem (V.mem _)) (V.mem _),D.row_eval _ (V.mem _) (N.lie_mem (V.mem _)),
    V.inv,V.inv,D.dual,ite_eq_left rfl,← V.act_apply,← V.act_apply,reg,reg] at he
  change _ = D.y i (V.act A a (D.u i)) * D.x i v
  linarith

end Diagonal

end QINilpotent.PaperI.Mark
