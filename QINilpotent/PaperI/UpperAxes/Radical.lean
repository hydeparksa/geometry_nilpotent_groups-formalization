module

public import QINilpotent.PaperI.UpperAxes.Readings

/-! In the remaining terms one argument is in the radical of the form on the common kernel. -/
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

noncomputable def rest (i : ι) : Dual ℝ U :=
  (τ.flip (A.s i)).comp (LinearMap.id - minusMap T τ)

include P in
theorem radical_pair (x y : U) : τ (x - minusMap T τ x) y =
    ∑ i, rest (τ := τ) (A := A) i x * A.p i y := by
  let z := x - minusMap T τ x
  have hz : z ∈ T.common ⊓ orth τ T.common := inside _ _
  have hx (i) : τ z (A.e i) = 0 := by rw [P.skew,P.clean,neg_zero]
  change τ z y = _
  conv_lhs => rw [A.expansion y]
  rw [map_add,mem_orth.mp hz.2 _ (A.hidden_mem y),add_zero,_root_.map_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [map_add,map_smul,hx,smul_zero,zero_add,map_smul,smul_eq_mul,mul_comm]
    rfl

end Plan

end QINilpotent.PaperI.Upper
