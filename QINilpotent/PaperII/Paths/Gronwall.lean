module

public import QINilpotent.PaperII.Energy.Reduction

/-! A squared Gronwall estimate for an absolutely continuous line.
Working with the scalar norm avoids differentiability assumptions
on the norm of the Lie algebra. -/
@[expose] public section
namespace QINilpotent.PaperII.Energy
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Degree
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem deriv_norm {f : ℝ → E} {t : ℝ} {d : E} (h : HasDerivAt f d t)
    (hd : DifferentiableAt ℝ (fun t => ‖f t‖) t) :
    ‖deriv (fun t => ‖f t‖) t‖ ≤ ‖d‖ := by
  apply le_of_tendsto_of_tendsto hd.hasDerivAt.tendsto_slope_zero.norm
    h.tendsto_slope_zero.norm
  filter_upwards with s
  rw [norm_smul,norm_smul]
  exact mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (norm_nonneg _)

theorem weighted_deriv {f : ℝ → E} {t A b : ℝ} {d : E} (h : HasDerivAt f d t)
    (hd : DifferentiableAt ℝ (fun t => ‖f t‖) t)
    (bound : ‖d‖^2 ≤ A * ‖f t‖^2 + b) (ha : 0 ≤ A) (ht : 0 ≤ t) (hb : 0 ≤ b) :
    deriv (fun s => Real.exp (-(A+1)*s) * ‖f s‖^2) t ≤ b := by
  have sq := pow_le_pow_left₀ (norm_nonneg _) (deriv_norm h hd) 2
  rw [Real.norm_eq_abs,sq_abs] at sq
  have diff := (((hasDerivAt_id' t).const_mul (-(A+1))).exp).fun_mul (hd.hasDerivAt.fun_pow 2)
  rw [diff.deriv]
  have z : Real.exp (-(A+1)*t) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht)
  let a := deriv (fun t => ‖f t‖) t
  have m : -(A+1)*‖f t‖^2 + 2*‖f t‖*a ≤ b := by
    change a^2 ≤ _ at sq
    nlinarith [sq_nonneg (‖f t‖ - a)]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left m (Real.exp_pos (-(A+1)*t)).le).trans
    (mul_le_of_le_one_left hb z))
  dsimp [a]
  norm_num
  exact le_of_eq (by ring)

theorem line_gronwall {f : ℝ → E} (hf : LocallyLipschitz f) {A : ℝ} (ha : 0 ≤ A)
    {u : ℝ → ℝ} (hu : IntegrableOn u (Ioc 0 1)) (hn : ∀ t, 0 ≤ u t)
    (h : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), ∃ d : E,
      HasDerivAt f d t ∧ ‖d‖^2 ≤ A * ‖f t‖^2 + u t) :
    ‖f 1‖^2 ≤ Real.exp (A+1) * (‖f 0‖^2 + ∫ t in Ioc (0 : ℝ) 1, u t) := by
  let w (s : ℝ) := Real.exp (-(A+1)*s) * ‖f s‖^2
  have lf : LocallyLipschitz (fun x => ‖f x‖) := lipschitzWith_one_norm.locallyLipschitz.comp hf
  have smooth : ContDiff ℝ 1 (fun z : ℝ × ℝ => Real.exp (-(A+1)*z.1) * z.2^2) := by fun_prop
  have lw : LocallyLipschitz w := smooth.locallyLipschitz.comp
    (LipschitzWith.id.locallyLipschitz.prodMk lf)
  have ac := local_ac w lw 1
  have sub : w 1 - w 0 ≤ ∫ t in Ioc (0 : ℝ) 1, u t := by
    rw [← ac.integral_deriv_eq_sub,intervalIntegral.integral_of_le zero_le_one]
    apply integral_mono_ae ac.intervalIntegrable_deriv.1 hu
    filter_upwards [h,ae_restrict_of_ae (line_ae lf),ae_restrict_mem measurableSet_Ioc]
      with t ht hd hm
    obtain ⟨d,hd',bd⟩ := ht
    exact weighted_deriv hd' hd bd ha hm.1.le (hn _)
  simp only [w,mul_one,mul_zero,Real.exp_zero,one_mul,Real.exp_neg] at sub
  rw [← inv_mul_le_iff₀ (Real.exp_pos _)]
  linarith

end QINilpotent.PaperII.Energy
