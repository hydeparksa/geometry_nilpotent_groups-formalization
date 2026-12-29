module

public import QINilpotent.PaperI.UpperMixed.Square

/-! The linear reading of the time direction is a combination of the passive coordinates. -/
@[expose] public section
namespace QINilpotent.PaperI.Upper
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise
open Cuts PaperII.Weak Geometry
open Estimates Transfer Areas Measure Powers
open Ordered
open scoped RealInnerProductSpace

variable {ι κ Λ : Type} {U : Type*} [AddCommGroup U] [Module ℝ U]
    {T : Triple U ℝ} {τ : U →ₗ[ℝ] Dual ℝ U} [Fintype ι] [DecidableEq ι] {A : Diagonal T ι}

namespace Plan
variable (P : Plan A τ κ Λ)

noncomputable def factor (i : ι) := τ (A.s i) P.y

theorem clock_expansion : τ.flip P.y = ∑ i, P.factor i • A.p i := by
  ext x
  have hz : τ (A.hidden x) P.y = 0 := by
    rw [P.skew,mem_orth.mp P.silent _ (A.hidden_mem x),neg_zero]
  rw [LinearMap.flip_apply,LinearMap.sum_apply]
  conv_lhs => rw [A.expansion x]
  simp only [map_add,LinearMap.add_apply,hz,add_zero,_root_.map_sum,LinearMap.sum_apply,
    map_smul,LinearMap.smul_apply,smul_eq_mul,P.clean,mul_zero,zero_add,factor]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end Plan

end QINilpotent.PaperI.Upper
