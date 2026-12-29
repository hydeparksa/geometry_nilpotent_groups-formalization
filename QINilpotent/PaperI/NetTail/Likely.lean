module

public import QINilpotent.PaperI.NetTail.Union

/-! A stretched exponential estimate for each fixed word complexity, with the exponent independent of that complexity. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {P Q : ℕ → ℝ → Ω → Prop}

def Likely (μ : Measure Ω) (P : ℕ → ℝ → Ω → Prop) :=
  ∃ η : ℝ, 0 < η ∧ ∀ n : ℕ, ∀ᶠ H : ℝ in atTop,
    μ.real {ω | ¬ P n H ω} ≤ Real.exp (-(H^η))

variable [IsFiniteMeasure μ]

namespace Likely

theorem mono (h : Likely μ P)
    (imp : ∀ n, ∀ᶠ H : ℝ in atTop, ∀ ω, P n H ω → Q n H ω) : Likely μ Q := by
  obtain ⟨η,he,h⟩ := h
  refine ⟨η,he,fun n => ?_⟩
  filter_upwards [h n,imp n] with H hb hi
  refine le_trans (measureReal_mono ?_ (measure_ne_top μ _)) hb
  exact fun ω hw hp => hw (hi ω hp)

theorem and (h : Likely μ P) (k : Likely μ Q) : Likely μ (fun n H ω => P n H ω ∧ Q n H ω) := by
  obtain ⟨η,he,h⟩ := h
  obtain ⟨ξ,ha,k⟩ := k
  have hp := lt_min he ha
  refine ⟨min η ξ / 2,by positivity,fun n => ?_⟩
  filter_upwards [h n,k n,absorb_power hp 1,eventually_ge_atTop (2:ℝ)] with H hm hn ht hH
  have hH' : 1 ≤ H := by linarith
  have h₁ := Real.rpow_le_rpow_of_exponent_le hH' (min_le_left η ξ)
  have h₂ := Real.rpow_le_rpow_of_exponent_le hH' (min_le_right η ξ)
  have hs : {ω | ¬ (P n H ω ∧ Q n H ω)} ⊆ {ω | ¬ P n H ω} ∪ {ω | ¬ Q n H ω} :=
    fun ω => not_and_or.mp
  refine (measureReal_mono hs (measure_ne_top μ _)).trans ((measureReal_union_le _ _).trans
    ((add_le_add (hm.trans (Real.exp_le_exp.mpr (neg_le_neg h₁)))
      (hn.trans (Real.exp_le_exp.mpr (neg_le_neg h₂)))).trans (le_trans ?_ ht)))
  rw [← two_mul,pow_one]
  exact mul_le_mul_of_nonneg_right hH (Real.exp_pos _).le

end Likely

end QINilpotent.PaperI.Geometry
