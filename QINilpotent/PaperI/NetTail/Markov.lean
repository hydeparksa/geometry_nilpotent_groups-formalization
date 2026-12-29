module

public import QINilpotent.PaperI.IntrinsicGrowth.Lower
public import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

/-! A real-valued version of Markov's inequality at an arbitrary finite moment. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry
open Module Set
open PaperII Detection Mark Scaling Filter Topology MeasureTheory
open scoped NNReal ENNReal Pointwise

variable {Ω I : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r : I → ℝ} {a b : ℝ} {x : I → Ω → ℝ}

theorem markov_exponential {E : Type*} [NormedAddCommGroup E] {f : Ω → E}
    {p : ℝ≥0∞} (hp : 2 ≤ p) (ht : p ≠ ∞) (hf : HasMoments μ f)
    {R : ℝ} (hR : 0 < R) (h : lpNorm f p μ ≤ R * Real.exp (-1)) :
    μ.real {ω | R ≤ ‖f ω‖} ≤ Real.exp (-p.toReal) := by
  have hp₀ : p ≠ 0 := (lt_of_lt_of_le (by norm_num) hp).ne'
  have m := mul_meas_ge_le_pow_eLpNorm' μ hp₀ ht (f := f) (ENNReal.ofReal R)
  have he : {ω | ENNReal.ofReal R ≤ ‖f ω‖ₑ} = {ω | R ≤ ‖f ω‖} := by
    ext ω
    simp only [Set.mem_ofPred,← ofReal_norm,ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)]
  rw [he] at m
  have hm := ENNReal.toReal_mono
    (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg (hf p ht).eLpNorm_ne_top) m
  rw [ENNReal.toReal_mul,← ENNReal.toReal_rpow,← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal hR.le] at hm
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hR p.toReal)
  refine hm.trans ?_
  have h' := Real.rpow_le_rpow lpNorm_nonneg h ENNReal.toReal_nonneg (z := p.toReal)
  rwa [Real.mul_rpow hR.le (Real.exp_pos _).le,← Real.exp_mul,neg_one_mul] at h'

end QINilpotent.PaperI.Geometry
