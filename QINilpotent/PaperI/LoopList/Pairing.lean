module

public import QINilpotent.PaperI.LoopList.Trial
public import QINilpotent.PaperI.MarkSmall.Compare

/-! The second marking as a scalar reader and the fixed bilinear form contributed by the section. -/
@[expose] public section
namespace QINilpotent.PaperI.Loops
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
variable {M U : Type*} [LieRing M] [LieAlgebra ℝ M] [AddCommGroup U] [Module ℝ U]
    {I : LieIdeal ℝ M} (V : Piece I (second I) U) (p : Dual ℝ M)
    (kill : ∀ a ∈ fourth I, p a = 0)

noncomputable def psi : M →ₗ[ℝ] Dual ℝ U := (((bracket M).comp V.s).compr₂ p).flip

theorem psi_apply (a : M) (x : U) : psi V p a x = secondRow V p x a := rfl

noncomputable def tau : U →ₗ[ℝ] Dual ℝ U := ((psi V p).comp V.s).flip

noncomputable def reader : M →ₗ[ℝ] Dual ℝ U :=
  (psi V p).comp (LinearMap.id - V.s.comp V.p)

theorem reader_apply (a : M) (x : U) :
    reader V p a x = secondRow V p x (a - V.s (V.p a)) := rfl

include kill

theorem psi_kill {a : M} (ha : a ∈ second I) {x : U} (hx : x ∈ (tensor V p).first) :
    psi V p a x = 0 :=
  kill_bracket (secondRow V p x) I I (fun _ hy _ hz =>
    (second_bracket V p kill x hy hz).trans ((tensor V p).mem_first.mp hx _ _)) a ha

theorem reader_bracket {y z : M} (hy : y ∈ I) (hz : z ∈ I) (x : U) :
    reader V p ⁅y,z⁆ x = (tensor V p).T x (V.p y) (V.p z) := by
  rw [reader_apply,V.kill _ (LieSubmodule.lie_mem_lie hy hz),map_zero,sub_zero]
  exact second_bracket V p kill x hy hz

theorem reader_congr {a b : M} (h : a - b ∈ third I) : reader V p a = reader V p b := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  ext x
  rw [reader_apply,V.kill _ (third_le _ h),map_zero,sub_zero,LinearMap.zero_apply]
  exact secondRow_kill V p kill x h

end QINilpotent.PaperI.Loops
