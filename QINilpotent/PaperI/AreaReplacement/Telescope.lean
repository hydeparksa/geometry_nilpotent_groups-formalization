module

public import QINilpotent.PaperI.AreaReplacement.Field

/-! The boundary terms up to a given scale cost at most a constant times that scale to γ. -/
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

theorem factor : ∃ C : ℝ, 2 ≤ C ∧ C+2^γ ≤ C*2^γ := by
  have hp := sub_pos.mpr (Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) h.pos)
  refine ⟨2+2^γ/(2^γ-1), le_add_of_nonneg_right (by positivity), ?_⟩
  have hi := div_mul_cancel₀ ((2:ℝ)^γ) hp.ne'
  linarith

theorem telescope [IsFiniteMeasure μ] {C : ℝ} (hc : 2 ≤ C) (he : C+2^γ ≤ C*2^γ)
    (n : ℕ) (t : ℝ) :
    Bound (fun p => C*K p*(2^n:ℝ)^γ)
      (U.window A (2^n) t - U.primitive t (U.partialField A n)) := by
  induction n with
  | zero =>
    rw [Flow.partialField,pow_zero,unit_window]
    refine (h.origin.sub (U.bound t h.origin)).mono fun p => ?_
    rw [Real.one_rpow,mul_one,← two_mul]
    exact mul_le_mul_of_nonneg_right hc (h.cost.nonneg _)
  | succ n ih =>
    rw [Flow.partialField,pow_succ',U.primitive_add,add_comm (U.primitive _ _),
      ← sub_sub,h.double (by positivity),add_comm _ (_-_),add_sub_assoc]
    have hb := h.boundary_bound (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := n))
    refine ((hb.sub (U.bound t hb)).add ih).mono fun p => ?_
    rw [Real.mul_rpow (by norm_num) (by positivity)]
    have hi := mul_le_mul_of_nonneg_right he
      (mul_nonneg (h.cost.nonneg p) (Real.rpow_nonneg (by positivity : 0 ≤ (2^n:ℝ)) γ))
    linarith

end AlmostAdditive

end QINilpotent.PaperI.Areas
