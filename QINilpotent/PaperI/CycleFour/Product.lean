module

public import QINilpotent.PaperI.CycleNormal.Conclusion
public import Mathlib.MeasureTheory.Function.Holder

/-! The multiplication map on fourth moments with values in the real Hilbert space. -/
@[expose] public section
namespace QINilpotent.PaperI.Mark
open Module Set
open Cuts Filter Topology MeasureTheory PaperII.Weak
open scoped RealInnerProductSpace

universe u
variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}

scoped instance four_ge : Fact ((1 : ENNReal) ≤ 4) := ⟨by norm_num⟩

scoped instance four_two : ENNReal.HolderTriple 4 4 2 where
  inv_add_inv_eq_inv := by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    norm_num

abbrev Fourth {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) := Lp ℝ 4 μ

noncomputable def times : Fourth μ →L[ℝ] Fourth μ →L[ℝ] Hilbert μ :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL μ 4 4 2

theorem times_ae (x y : Fourth μ) :
    times x y =ᵐ[μ] fun ω => x ω * y ω :=
  (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2) x y

theorem times_comm (x y : Fourth μ) : times x y = times y x := by
  apply Lp.ext
  filter_upwards [times_ae x y,times_ae y x] with ω hx hy
  rw [hx,hy,mul_comm]

theorem times_bound (x y : Fourth μ) : ‖times x y‖ ≤ ‖x‖ * ‖y‖ := by
  simpa only [ContinuousLinearMap.opNorm_mul,one_mul] using!
    (ContinuousLinearMap.mul ℝ ℝ).norm_holder_apply_apply_le (r := 2) x y

variable [IsProbabilityMeasure μ]

noncomputable def embed : Fourth μ →L[ℝ] Hilbert μ := times (Lp.const 4 μ (1:ℝ))

theorem embed_ae (u : Fourth μ) : embed u =ᵐ[μ] u := by
  filter_upwards [times_ae (Lp.const 4 μ (1:ℝ)) u,Lp.coeFn_const 4 μ (1:ℝ)] with ω he ho
  rw [embed,he,ho,Function.const_apply,one_mul]

theorem embed_le (u : Fourth μ) : ‖embed u‖ ≤ ‖u‖ := by
  simpa [Lp.norm_const _ _ _ (by norm_num : (4:ENNReal) ≠ 0)] using!
    times_bound (Lp.const 4 μ (1:ℝ)) u

end QINilpotent.PaperI.Mark
