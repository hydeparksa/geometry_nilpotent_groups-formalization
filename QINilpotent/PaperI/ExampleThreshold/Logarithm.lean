module

public import QINilpotent.PaperI.ExampleThreshold.Theorem

/-! Sharpness of the logarithmic order for the square-root envelope. Taking one constant step at every scale produces a negative multiple of log j up to a bounded error. -/
@[expose] public section
namespace QINilpotent.PaperI.Examples.Pulse
open Module Set Filter Topology
open Heis Contact Real Metric MeasureTheory Paths Heis.Turn
open Contact.Waves (A smoothA)
open scoped NNReal ENNReal

open Examples.Lattice (Ω)
open Cuts Mark
open scoped RealInnerProductSpace
open Threshold (radius radius_one)

open Threshold.Selection

noncomputable def straight : Schedule :=
  ⟨fun _ => 1,fun _ => (false,false),fun _ => ⟨zero_le_one,le_rfl⟩⟩

theorem sqrt_envelope : Threshold.Envelope Real.sqrt := by
  refine ⟨fun _ h => Real.sqrt_pos.mpr (zero_lt_one.trans_le h),fun _ _ _ _ h =>
    Real.sqrt_le_sqrt h,fun x hx y _ h => ?_⟩
  have hp := zero_lt_one.trans_le (show 1 ≤ x from hx)
  have he (r : ℝ) (hr : 0 < r) : √r / r = (√r)⁻¹ := by
    have := Real.sqrt_pos.mpr hr
    field_simp
    rw [Real.sq_sqrt hr.le]
  dsimp only
  rw [he x hp,he y (hp.trans_le h)]
  exact (inv_le_inv₀ (Real.sqrt_pos.mpr (hp.trans_le h)) (Real.sqrt_pos.mpr hp)).mpr
    (Real.sqrt_le_sqrt h)

theorem straight_growth : straight.Growth Real.sqrt := by
  have hl : (1:ℝ) < 4 := by norm_num
  have he (i : ℕ) : cap Real.sqrt 4 i = 1 := by
    rw [cap,div_self (by positivity),min_self]
  have hb (i : ℕ) : 0 ≤ straight.a i ∧ straight.a i ≤ allowance Real.sqrt 4 i := by
    have hs : Chosen (fourth 4) (cap Real.sqrt 4) i := by
      intro j
      rw [he,he,one_mul]
      exact decay_one (fourth_pos hl) (fourth_lt hl) _ _
    rw [allowance,kept,ite_eq_left hs,he]
    simp [straight]
  exact ⟨_,mul_pos (constant_pos hl) (zero_lt_one.trans hl),fun _ hr =>
    estimate sqrt_envelope hl hb hr⟩

theorem logarithmic (L : Law straight) {z : ℕ → Values Plane (Hilbert L.μ)} (hz : L.PlainAt z) :
    L.Control Real.sqrt ∧ ∃ c : ℝ, c < 0 ∧ ∃ B : ℝ, ∀ j : ℕ, 1 ≤ j →
      |L.change.qseq O z j X - c * log j| ≤ B := by
  obtain ⟨_,h⟩ := L.correction X
  obtain ⟨K,hK⟩ := h.abs.bddAbove_range
  have hk (j) : |L.remainder X j| ≤ K := hK (mem_range_self j)
  have hp : log 16 > 0 := log_pos (by norm_num)
  refine ⟨L.control straight_growth,stride/log 16,div_neg_of_neg_of_pos stride_neg hp,
    2*|stride|+K,fun j hj => ?_⟩
  have h₁ := L.corrected hz X rfl (active j)
  simp only [straight,mat_apply,linear_apply,Turn.act,X,Finset.sum_const,Finset.card_range,
    mul_one,nsmul_eq_mul] at h₁
  change L.change.qseq O z j X = (count j:ℝ) * stride + L.remainder X j at h₁
  rw [h₁,show (count j:ℝ) * stride + L.remainder X j - stride / log 16 * log j =
    stride * ((count j:ℝ) - log j / log 16) + L.remainder X j by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ (hk j))
  rw [abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (count_log _ hj) (abs_nonneg _)

end QINilpotent.PaperI.Examples.Pulse
