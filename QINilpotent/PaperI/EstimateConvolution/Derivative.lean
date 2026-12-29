module

public import QINilpotent.PaperI.EstimateField.Word
public import QINilpotent.PaperI.EstimateConvolution.Basic

/-! Differentiating a Schwartz marginal. This proves both convolution
identities, including the sign convention for right derivatives. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff SchwartzMap

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [FiniteDimensional ℝ L] [IsTopologicalGroup G] {c : ℕ}
    (C : CentralFiltration e c)

theorem leftS_marginal {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (μ : Measure Y) [μ.HasTemperateGrowth] {F : L × Y → ℝ}
    (r : Rapid (fun _ : Unit => 0) (fun _ => F)) {f : 𝓢(L, ℝ)}
    (eq : ∀ x, f x = ∫ y, F (x,y) ∂μ) (v x : L) :
    leftS C v f x = ∫ y, leftDeriv e v (fun z => F (z,y)) x ∂μ := by
  rw [leftS_apply,funext eq,(r.differentiate μ () x).fderiv,
    ContinuousLinearMap.integral_apply (r.partial.integrable μ () x)]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  have sm : ContDiff ℝ ∞ (fun z => F (z,y)) :=
    (r.smooth ()).comp (contDiff_id.prodMk contDiff_const)
  have he := ChartPolynomial.gradient_exp C.smooth (chart_smooth e sm) x v
  have heq : (((fun z => F (z,y)) ∘ e.exp.symm) ∘ e.exp) = fun z => F (z,y) := by
    funext z
    simp
  rw [heq] at he
  have d : HasFDerivAt (fun z => F (z,y))
      ((fderiv ℝ F (x,y)).comp (ContinuousLinearMap.inl ℝ L Y)) x :=
    ((r.smooth ()).differentiable (by simp) (x,y)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).prodMk (hasFDerivAt_const y x))
  rw [d.fderiv] at he
  exact he.symm

variable [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsAddHaarMeasure ν]

theorem leftS_conv (v : L) (f g : 𝓢(L, ℝ)) :
    leftS C v (convS C ν f g) = convS C ν f (leftS C v g) := by
  ext x
  rw [leftS_marginal C ν (rapid_product C f g) (convS_apply C ν f g),convS_apply]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  have sm : ContDiff ℝ ∞ (fun z => g (e.product (-y,z)) * f y) :=
    (g.smooth'.comp (C.smooth.comp (contDiff_const.prodMk contDiff_id))).mul contDiff_const
  apply (left_at C.smooth sm v x).unique
  simp only [← prod_assoc]
  exact (leftS_at C v g (e.product (-y,x))).mul_const (f y)

theorem rightS_conv (D : Dilations G) (v : L) (f g : 𝓢(L, ℝ)) :
    rightS C v (convS C ν f g) = convS C ν (rightS C v f) g := by
  simp only [rightS,ContinuousLinearMap.comp_apply,reflect_convS C ν D,leftS_conv]
  have eq : reflectS (reflectS g) = g := by
    ext x
    change g (- -x) = g x
    rw [neg_neg]
  rw [eq]

theorem rightW_conv (D : Dilations G) {ι : Type*} (X : ι → L) (w : List ι)
    (f g : 𝓢(L, ℝ)) :
    rightW C X w (convS C ν f g) = convS C ν (rightW C X w f) g := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    rw [rightW_cons,ContinuousLinearMap.comp_apply,ih,rightS_conv C ν D,
      ContinuousLinearMap.comp_apply]

end QINilpotent.PaperI.Estimates
