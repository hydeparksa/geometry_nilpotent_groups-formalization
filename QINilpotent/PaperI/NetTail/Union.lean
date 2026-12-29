module

public import QINilpotent.PaperI.NetTail.Vector

/-! Polynomially many exceptional sets still have a stretched exponential bound with a common smaller exponent. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r : I → ℝ} {a b : ℝ} {x : I → Ω → ℝ}

theorem absorb_power {η : ℝ} (h : 0 < η) (m : ℕ) :
    ∀ᶠ H : ℝ in atTop, H^m * Real.exp (-(H^η)) ≤ Real.exp (-(H^(η/2))) := by
  have he : 0 < η/2 := by positivity
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop he).eventually (eventually_ge_atTop 2),
    ((isLittleO_log_rpow_atTop he).const_mul_left (m : ℝ)).bound zero_lt_one]
    with H hH hp hl
  have hl' : (m:ℝ) * Real.log H ≤ H^(η/2) := by
    rw [one_mul,Real.norm_of_nonneg (by positivity : 0 ≤ H^(η/2))] at hl
    exact (le_abs_self _).trans hl
  have eq : H^η = H^(η/2) * H^(η/2) := by rw [← Real.rpow_add hH,add_halves]
  rw [← Real.rpow_natCast,Real.rpow_def_of_pos hH (m:ℝ),← Real.exp_add,Real.exp_le_exp,eq]
  nlinarith [mul_comm (m:ℝ) (Real.log H)]

theorem union_tail [IsFiniteMeasure μ] {S : Set Ω} {J : Finset I} {T : I → Set Ω}
    {H η : ℝ} {m : ℕ} (cover : S ⊆ ⋃ j ∈ J, T j)
    (card : (J.card : ℝ) ≤ H^m)
    (each : ∀ j ∈ J, μ.real (T j) ≤ Real.exp (-(H^η))) :
    μ.real S ≤ H^m * Real.exp (-(H^η)) := by
  refine (measureReal_mono cover (measure_ne_top μ _)).trans ((measureReal_biUnion_finset_le J T).trans ?_)
  refine (Finset.sum_le_sum each).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right card (Real.exp_pos _).le

end QINilpotent.PaperI.Geometry
