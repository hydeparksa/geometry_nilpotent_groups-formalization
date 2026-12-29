module

public import QINilpotent.PaperI.EstimateConvolution.Sweep

/-! The two forms of a convolution with a dilated heat kernel. The
normalisation for large radii uses the actual grading. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff SchwartzMap

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [FiniteDimensional ℝ L] [IsTopologicalGroup G] {c : ℕ}
    (C : CentralFiltration e c)
    (A : GradedScale e)
    [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsAddHaarMeasure ν]

theorem conv_small (D : Dilations G) {r : ℝ} (hr : 0 < r) (le : r ≤ 1) (f g : 𝓢(L, ℝ)) :
    convS C ν f (A.push hr g) = sweep C A ν false r g f := by
  ext x
  rw [convS_flip C ν D, sweep_apply C A ν false (by rw [Real.norm_of_nonneg hr.le]; exact le)]
  have eq := A.integral_push ν hr g (fun y => f (e.product (x,-y)))
  simp only [smul_eq_mul] at eq
  simp only [move,Bool.false_eq_true,↓reduceIte]
  simpa only [mul_comm] using eq

theorem conv_large {r : ℝ} (hr : 0 < r) (he : 1 ≤ r) (f g : 𝓢(L, ℝ)) :
    convS C ν f (A.push hr g) =
      A.push hr (sweep C A ν true r⁻¹ f g) := by
  ext x
  have hn : ‖r⁻¹‖ ≤ 1 := by rw [Real.norm_of_nonneg (by positivity)]; exact inv_le_one_of_one_le₀ he
  rw [convS_apply,A.push_apply,sweep_apply C A ν true hn,← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  dsimp only
  rw [A.push_apply,A.product,map_neg,mul_assoc]
  rfl

theorem sweep_zero (f g : 𝓢(L, ℝ)) (hg : (∫ y, g y ∂ν) = 1) :
    sweep C A ν false 0 g f = f := by
  ext x
  rw [sweep_apply C A ν false (by simp)]
  simp [move,A.zero,ExpChart.product,e.zero,integral_const_mul,hg]

theorem conv_zero (D : Dilations G) {q : ℝ} (hq : 1 < q)
    (f g : 𝓢(L, ℝ)) (hg : (∫ y, g y ∂ν) = 1) :
    Tendsto (fun j : ℕ => convS C ν f
      (A.push (inv_pos.mpr (pow_pos (zero_lt_one.trans hq) j)) g)) atTop (𝓝 f) := by
  have lim : Tendsto (fun j : ℕ => (q^j)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt hq)
  have k := ((sweep_continuous C A ν false g f).tendsto 0).comp lim
  rw [sweep_zero C A ν f g hg] at k
  exact k.congr' (Eventually.of_forall fun j => (conv_small C A ν D _
    (inv_le_one_of_one_le₀ (one_le_pow₀ hq.le)) f g).symm)

end QINilpotent.PaperI.Estimates
