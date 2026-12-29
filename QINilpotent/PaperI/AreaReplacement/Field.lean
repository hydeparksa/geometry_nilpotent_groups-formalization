module

public import QINilpotent.PaperI.AreaReplacement.Window

/-! The stationary field is the sum of the normalised dyadic midpoint defects. -/
@[expose] public section
namespace QINilpotent.PaperI.Areas
open Module Set
open Cuts Mark Scaling Filter Topology MeasureTheory
open scoped RealInnerProductSpace ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

noncomputable def Flow.partialField (U : Flow μ) (A : ℝ → Hilbert μ) : ℕ → Hilbert μ
  | 0 => A 1
  | n+1 => U.partialField A n + U.layer A (2^n)

variable {K : ℝ≥0∞ → ℝ} {γ d : ℝ} {U : Flow μ} {A : ℝ → Hilbert μ}

namespace AlmostAdditive
variable (h : AlmostAdditive U A γ K)
include h

theorem ratio : (2:ℝ)^(γ-1) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (sub_neg.mpr h.small)

omit h in
theorem ratio_pow (γ : ℝ) (n : ℕ) :
    ((2:ℝ)^(γ-1))^n = (2^n:ℝ)^γ/(2^n) := by
  rw [← Real.rpow_mul_natCast (by norm_num),mul_comm,Real.rpow_natCast_mul (by norm_num),
    Real.rpow_sub_one (by positivity)]

theorem successive (n : ℕ) :
    Bound (fun p => K p*((2:ℝ)^(γ-1))^n) (U.partialField A (n+1)-U.partialField A n) := by
  rw [Flow.partialField, add_sub_cancel_left, Flow.layer]
  have hr : 1 ≤ (2^n:ℝ) := one_le_pow₀ (by norm_num)
  refine ((h.split (2^n) (2^n) (by positivity) (by positivity) (by linarith)).scale
    (show 0 ≤ (2*(2^n:ℝ))⁻¹ by positivity)).mono fun p => ?_
  have hi := pow_le_pow_of_le_one (by positivity) h.ratio.le (Nat.le_succ n)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hi (h.cost.nonneg p))
  rw [ratio_pow,pow_succ',← two_mul]
  exact le_of_eq (by ring)

theorem field [IsFiniteMeasure μ] :
    ∃ H : Hilbert μ, PolyMoments μ H ∧ ∀ n : ℕ,
      Bound (fun p => K p*((2:ℝ)^(γ-1))^n/(1-2^(γ-1))) (H-U.partialField A n) :=
  Bound.geometric h.cost (by positivity) h.ratio
    (by rw [Flow.partialField]; exact h.unit 1 ⟨zero_le_one,le_rfl⟩) h.successive

end AlmostAdditive

end QINilpotent.PaperI.Areas
