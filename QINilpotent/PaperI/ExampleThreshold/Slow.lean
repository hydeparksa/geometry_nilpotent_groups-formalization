module

public import QINilpotent.PaperI.ExampleThreshold.Logarithm
public import Mathlib.Analysis.PSeries

/-! The envelope just below the square root in the discussion after the threshold theorem. Its geometric test is bounded below by the harmonic series. -/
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

noncomputable def slow (r : ℝ) := √(r / log (2+r))

theorem log_denominator {x : ℝ} (h : 1 ≤ x) : 0 < log (2+x) := Real.log_pos (by linarith)

theorem log_slope {x y : ℝ} (hx : 1 ≤ x) (h : x ≤ y) :
    x * log (2+y) ≤ y * log (2+x) := by
  have hp := zero_lt_one.trans_le hx
  have h₁ := Real.log_le_sub_one_of_pos (show 0 < (2+x)⁻¹ by positivity)
  rw [Real.log_inv] at h₁
  have h₂ : x/(2+x) ≤ log (2+x) := by
    refine le_trans (b := 1-(2+x)⁻¹) ?_ (by linarith)
    field_simp
    linarith
  have h₃ := Real.log_le_sub_one_of_pos (show 0 < (2+y)/(2+x) from div_pos (by linarith) (by linarith))
  rw [Real.log_div (by linarith) (by linarith)] at h₃
  have hh := (mul_le_mul_of_nonneg_left h₃ hp.le).trans (show x*((2+y)/(2+x)-1) ≤
    (y-x)*log (2+x) from (le_of_eq (by field_simp; ring)).trans
      (mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr h)))
  linarith

theorem slow_envelope : Threshold.Envelope slow := by
  refine ⟨fun _ h => Real.sqrt_pos.mpr
    (div_pos (zero_lt_one.trans_le h) (log_denominator h)),?_,?_⟩
  · intro x hx y hy h
    exact Real.sqrt_le_sqrt ((div_le_div_iff₀ (log_denominator hx) (log_denominator hy)).mpr
      (log_slope hx h))
  intro x hx y hy h
  have hp := zero_lt_one.trans_le (show 1 ≤ x from hx)
  have he (r : ℝ) (hr : 1 ≤ r) : slow r / r = (√(r*log (2+r)))⁻¹ := by
    have hu := zero_lt_one.trans_le hr
    have hl := log_denominator hr
    rw [slow,Real.sqrt_div hu.le,Real.sqrt_mul hu.le]
    field_simp
    rw [Real.sq_sqrt hu.le]
  dsimp only
  rw [he x hx,he y hy]
  have hl := log_denominator hx
  have hm := log_denominator hy
  have hk := hp.trans_le h
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
    (Real.sqrt_le_sqrt (mul_le_mul h (Real.log_le_log (by positivity) (by linarith)) hl.le hk.le))

theorem slow_diverges : ¬ Threshold.IntegrableGrowth slow := by
  intro hi
  have hs := (Threshold.dyadic_criterion slow_envelope).mp hi
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 2).mp
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_) (hs.mul_left (log 2))
  have hr := Threshold.one_le_two n
  have h := log_denominator hr
  have hu : log (2+2^n) ≤ (↑(n+2 : ℕ) : ℝ)*log 2 := by
    rw [← Real.log_pow,pow_add]
    exact Real.log_le_log (by positivity) (by linarith)
  rw [Threshold.dyad,Threshold.term,slow,← sq,Real.sq_sqrt (by positivity)]
  have hn : (0:ℝ) < ↑(n+2) := by positivity
  field_simp
  linarith

theorem slow_example : Nonempty (Counterexample slow) := counterexample slow_envelope slow_diverges

end QINilpotent.PaperI.Examples.Pulse
