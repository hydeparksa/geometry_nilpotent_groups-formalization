module

public import QINilpotent.PaperI.NetTail.Markov

/-! One growing moment exponent controls every index above the same minimum radius. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r : I → ℝ} {a b : ℝ} {x : I → Ω → ℝ}

theorem power_moment {K : ℝ≥0∞ → ℝ} (h : Allowance K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ H : ℝ in atTop,
      2 ≤ H ^ η ∧ K (ENNReal.ofReal (H ^ η)) ≤ H ^ δ * Real.exp (-1) := by
  obtain ⟨C,m,hC,k⟩ := h.cost
  let η := δ / (m+1 : ℝ)
  have he : 0 < η := by unfold η; positivity
  have eq : δ = η * (m : ℝ) + η := by
    rw [← mul_add_one,show η = δ / (m+1 : ℝ) from rfl,div_mul_cancel₀ _ (by positivity)]
  have t := tendsto_rpow_atTop he
  refine ⟨η,he,?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ),t.eventually (eventually_ge_atTop 2),
    t.eventually (eventually_ge_atTop (C * 2^m / Real.exp (-1)))] with H hH hp hl
  have hp' : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (H^η) := by
    simpa using ENNReal.ofReal_le_ofReal hp
  refine ⟨hp,(k _ hp' ENNReal.ofReal_ne_top).trans ?_⟩
  rw [ENNReal.toReal_ofReal (by positivity)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (show 1 + H^η ≤ 2 * H^η by linarith) m) hC).trans ?_
  rw [mul_pow,← mul_assoc,eq,Real.rpow_add hH,Real.rpow_mul hH.le,Real.rpow_natCast,
    mul_assoc ((H^η)^m),mul_comm ((H^η)^m)]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ (Real.exp_pos _)).mp hl) (by positivity)

theorem scalar_tail (h : WithPower μ r a x) (hb : a < b) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ H : ℝ in atTop,
      ∀ i, H ≤ r i → μ.real {ω | (r i)^b ≤ ‖x i ω‖} ≤ Real.exp (-(H^η)) := by
  obtain ⟨K,hK,k⟩ := h.estimate
  obtain ⟨η,he,t⟩ := power_moment hK (sub_pos.mpr hb)
  refine ⟨η,he,?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ),t] with H hH m i hi
  have hH' := zero_lt_one.trans_le hH
  have hr := hH'.trans_le hi
  have hp : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (H^η) := by
    simpa using ENNReal.ofReal_le_ofReal m.1
  nth_rw 1 [← ENNReal.toReal_ofReal (show 0 ≤ H^η by positivity)]
  refine markov_exponential hp ENNReal.ofReal_ne_top (h.all i) (by positivity)
    ((k i _ (hH.trans hi) le_rfl _ hp ENNReal.ofReal_ne_top).trans ?_)
  refine (mul_le_mul_of_nonneg_right (m.2.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hH'.le hi (sub_nonneg.mpr hb.le)) (Real.exp_pos _).le))
    (Real.rpow_nonneg hr.le a)).trans ?_
  rw [mul_right_comm,← Real.rpow_add hr,sub_add_cancel]

end QINilpotent.PaperI.Geometry
