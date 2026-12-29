module

public import QINilpotent.PaperI.CycleNormal.Shear

/-! Contracting the normal form against the primitive and the quadratic fluctuation. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

variable {H : Type*} [LieRing H] [LieAlgebra ℝ H] {N : LieIdeal ℝ H}
    {U : Type*} [AddCommGroup U] [Module ℝ U] {V : Piece N (second N) U}
    {f : Dual ℝ H} {n : ℕ}
universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [FiniteDimensional ℝ H] [FiniteDimensional ℝ U]
namespace Diagonal
variable (D : Diagonal V f n)

omit [FiniteDimensional ℝ H] [FiniteDimensional ℝ U] in
theorem row_relation (v : U) {z : H} (hz : z ∈ second N) :
    (f.comp (bracket H (V.s v))) z = (∑ i, D.x i v • D.row i) z := by
  apply sub_eq_zero.mp
  rw [← LinearMap.sub_apply]
  refine kill_bracket _ N N ?_ z hz
  intro a ha b hb
  rw [LinearMap.sub_apply,LinearMap.comp_apply,bracket_apply,D.decompose v ha hb,sub_eq_zero]
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]

omit [FiniteDimensional ℝ U] in
theorem simple_contract (x : H) (t : Hilbert μ) (r : Values H (Hilbert μ)) :
    f (pair (bracket H) (simple x t) r) = ⟪t,r (f.comp (bracket H x))⟫ := by
  induction r using Mark.induction with
  | zero => simp
  | add p q hp hq => simp only [map_add,LinearMap.add_apply,inner_add_right,hp,hq]
  | pure v z =>
    rw [on_simple,map_smul,simple_apply,real_inner_smul_right,smul_eq_mul,LinearMap.comp_apply]
    exact mul_comm _ _

theorem contract (p : Values U (Hilbert μ)) {r : Values H (Hilbert μ)}
    (hr : Within (second N) r) :
    f (pair (bracket H) (push V.s p) r) = ∑ i, ⟪p (D.x i),r (D.row i)⟫ := by
  induction p using Mark.induction with
  | zero => simp
  | add p q hp hq =>
    simp only [map_add,LinearMap.add_apply,inner_add_left,hp,hq,Finset.sum_add_distrib]
  | pure v t =>
    rw [push_simple,simple_contract,hr.row (g := ∑ i, D.x i v • D.row i)
      (fun _ hz => D.row_relation v hz)]
    simp only [map_sum,map_smul,inner_sum,real_inner_smul_right,simple_apply,real_inner_smul_left]

end Diagonal

end QINilpotent.PaperI.Mark
