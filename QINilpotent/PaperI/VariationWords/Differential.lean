module

public import QINilpotent.PaperI.VariationWords.Limits

/-! The superlinear estimate yields a derivative, also in the presence of a fixed quadratic transport term. -/
@[expose] public section
namespace QINilpotent.PaperI.Geometry.Variation
open Module Set
open PaperII Filter Topology Metric
open scoped NNReal ContDiff Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a : E} {C : ℝ}

theorem superlinear (s : ℝ) (h : ∀ᶠ t in 𝓝 s,
    ‖f t - f s - (t-s) • a‖ ≤ C * scale s t ^ 2) : HasDerivAt f a s := by
  rw [hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro d hd
  have hc : Continuous (fun t => C * dist s t ^ (1/3:ℝ)) :=
    continuous_const.mul (Real.continuous_rpow_const (by norm_num) |>.comp
      (continuous_const.dist continuous_id))
  have small : C * dist s s ^ (1/3:ℝ) < d := by
    simpa [Real.zero_rpow (by norm_num : (1/3:ℝ) ≠ 0)] using hd
  filter_upwards [h,(hc.tendsto s).eventually (gt_mem_nhds small)] with t ht he
  refine ht.trans ?_
  rw [scale_sq,show (4/3:ℝ) = 1/3 + 1 by norm_num,
    Real.rpow_add_of_nonneg dist_nonneg (by norm_num) zero_le_one,Real.rpow_one,← mul_assoc,
    ← dist_eq_norm_sub,dist_comm t s]
  exact mul_le_mul_of_nonneg_right (le_of_lt he) dist_nonneg

theorem quadratic (s : ℝ) (q : E) (h : ∀ᶠ t in 𝓝 s, ∃ b : E,
    f t = f s + b + ((t-s) • a + (t-s)^2 • q) ∧ ‖b‖ ≤ C * scale s t ^ 2) :
    HasDerivAt f a s := by
  have d : HasDerivAt (fun t => (t-s)^2 • q) 0 s := by
    simpa using (((hasDerivAt_id' s).sub_const s).pow 2).smul_const q
  have g : HasDerivAt (fun t => f t - (t-s)^2 • q) a s := by
    apply superlinear (C := C)
    filter_upwards [h] with t ht
    obtain ⟨b,hb,hb'⟩ := ht
    simp only [hb,sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,zero_smul,sub_zero]
    convert hb' using 2
    abel
  have h' := g.add d
  rw [add_zero,show ((fun t => f t - (t-s)^2 • q) + fun t => (t-s)^2 • q) = f by
    ext t; simp] at h'
  exact h'

end QINilpotent.PaperI.Geometry.Variation
