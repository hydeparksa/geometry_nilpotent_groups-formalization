module

public import QINilpotent.PaperI.JointCycle.Rows
public import QINilpotent.PaperI.ExteriorShear.Diagonal

/-! Measurements of maximal rank still separate the third term. This is the only genericity argument required by the cycle calculation. -/
@[expose] public section
namespace QINilpotent.PaperI.OneThird
open Module Set
open Cuts Mark Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace ENNReal Pointwise
open PaperII Scaling Measure Areas

open Detection Kernels

variable {M U Z : Type*} [LieRing M] [LieAlgebra ℝ M]
    [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U]
    [AddCommGroup Z] [Module ℝ Z] {I : LieIdeal ℝ M}
    (V : Piece I (second I) U) (W : Piece (third I) (Detection.fourth I) Z)

theorem separates (hc : Central I) {x : M} (hx : x ∈ third I) (hne : x ≠ 0) :
    ∃ q : Dual ℝ Z, q ≠ 0 ∧ Maximal (tensor V W.p) q ∧ (q.comp W.p) x ≠ 0 := by
  let v : Dual ℝ Z →ₗ[ℝ] ℝ := {
    toFun q := q (W.p x)
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  by_contra hn
  have hv : v = 0 := by
    refine generic_ext (pencil (tensor V W.p)) fun q hq => ?_
    by_cases zero : q = 0
    · rw [zero,map_zero]
    exact by_contra fun h => hn ⟨q,zero,hq,h⟩
  have eq : W.p x = 0 := (forall_dual_apply_eq_zero_iff ℝ _).mp fun q =>
    LinearMap.congr_fun hv q
  have h := (W.zero x hx).mp eq
  rw [central_fourth hc,LieSubmodule.mem_bot] at h
  exact hne h

theorem kills_fourth (q : Dual ℝ Z) :
    ∀ x ∈ Detection.fourth I, (q.comp W.p) x = 0 := by
  intro x hx
  rw [LinearMap.comp_apply,W.kill x hx,map_zero]

end QINilpotent.PaperI.OneThird
