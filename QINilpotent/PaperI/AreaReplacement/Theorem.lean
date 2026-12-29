module

public import QINilpotent.PaperI.AreaReplacement.Telescope

/-! Stationary replacement on a flow, with the original exponent and polynomial moments. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

variable {K : ℝ≥0∞ → ℝ} {γ d : ℝ} {U : Flow μ} {A : ℝ → Hilbert μ}

namespace AlmostAdditive
variable (h : AlmostAdditive U A γ K)
include h

theorem tail [IsFiniteMeasure μ] {H : Hilbert μ} {t : ℝ} {n : ℕ} (ht : 0 ≤ t)
    (htn : t ≤ 2^n)
    (hh : Bound (fun p => K p*((2:ℝ)^(γ-1))^n/(1-2^(γ-1))) (H-U.partialField A n)) :
    Bound (fun p => (1-2^(γ-1))⁻¹*K p*(2^n:ℝ)^γ)
      (U.primitive t (H-U.partialField A n)) := by
  refine (U.primitive_bound ht hh).mono fun p => ?_
  have hk := h.cost.nonneg p
  have hp := sub_pos.mpr h.ratio
  refine (mul_le_mul_of_nonneg_right htn (by positivity)).trans_eq ?_
  rw [ratio_pow]
  field_simp

theorem replacement_bound [IsFiniteMeasure μ] :
    ∃ H : Hilbert μ, PolyMoments μ H ∧
      ∃ J : ℝ≥0∞ → ℝ, Allowance J ∧ ∀ t : ℝ, 1 ≤ t →
        Bound (fun p => J p*t^γ) (A t - U.primitive t H) := by
  obtain ⟨H,hH,hh⟩ := h.field
  obtain ⟨C,hc,he⟩ := h.factor
  let D := C + (1-2^(γ-1))⁻¹
  have hd : 0 ≤ D := add_nonneg (by linarith) (inv_nonneg.mpr (sub_nonneg.mpr h.ratio.le))
  refine ⟨H,hH,_,h.cost.scale
    (show 0 ≤ 2*3^γ + D*2^γ by positivity),fun t ht => ?_⟩
  obtain ⟨n,hn,hs⟩ := exists_nat_pow_near ht (by norm_num : (1:ℝ) < 2)
  have hr : (2:ℝ)^(n+1) ≤ 2*t := by rw [pow_succ']; gcongr
  have hh' := ((h.comparable ht hs.le hr).add (h.telescope hc he (n+1) t)).sub
    (h.tail (by linarith : 0 ≤ t) hs.le (hh _))
  rw [sub_add_sub_cancel, U.primitive_sub,sub_sub_sub_cancel_right] at hh'
  refine hh'.mono fun p => ?_
  have hi := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hr h.pos.le)
    (mul_nonneg hd (h.cost.nonneg p))
  rw [Real.mul_rpow (by norm_num) (by linarith)] at hi
  unfold D at *
  linarith

theorem replacement [IsFiniteMeasure μ] :
    ∃ H : Hilbert μ, PolyMoments μ H ∧ ArmCost γ (fun t => A t - U.primitive t H) := by
  obtain ⟨H,hH,J,hJ,hb⟩ := h.replacement_bound
  refine ⟨H,hH,_,hJ.add (h.cost.add hH.allowance),fun R hR t ht => ?_⟩
  rcases le_total 1 t with h1 | h1
  · exact (hb _ h1).mono fun p =>
      mul_le_mul (le_add_of_nonneg_right (add_nonneg (h.cost.nonneg p) (positive p H)))
        (Real.rpow_le_rpow ht.1 ht.2 h.pos.le) (Real.rpow_nonneg ht.1 _)
        (add_nonneg (hJ.nonneg p) (add_nonneg (h.cost.nonneg p) (positive p H)))
  refine ((h.unit t ⟨ht.1,h1⟩).sub (U.primitive_bound ht.1 (.of_poly hH))).mono fun p => ?_
  have hi := mul_le_of_le_one_left (positive p H) h1
  exact (add_le_add le_rfl hi).trans ((le_add_of_nonneg_left (hJ.nonneg p)).trans
    (le_mul_of_one_le_right
      (add_nonneg (hJ.nonneg p) (add_nonneg (h.cost.nonneg p) (positive p H)))
      (Real.one_le_rpow hR h.pos.le)))

end AlmostAdditive

end QINilpotent.PaperI.Areas
