module

public import QINilpotent.PaperI.EstimateConvolution.Product

/-! Convolution in exponential coordinates. A polynomial change of variables
in the tensor product gives a Schwartz integrand in both variables. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff SchwartzMap

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [FiniteDimensional ℝ L] [IsTopologicalGroup G] {c : ℕ}
    (C : CentralFiltration e c)
    [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsAddHaarMeasure ν]

omit [MeasurableSpace L] [BorelSpace L] in
include C in
theorem rapid_kernel {I : Type*} {z : I → ℝ} {f g : I → L → ℝ} (hf : Rapid z f)
    (hg : Rapid z g) : Rapid z (fun i (p : L × L) => g i (e.product (-p.2,p.1)) * f i p.2) := by
  let x := PolynomialMap.linear (LinearMap.fst ℝ L L)
  let y := PolynomialMap.linear (LinearMap.snd ℝ L L)
  have k := Integration.product C
  have a := (k.comp (y.neg.pair x)).pair y
  have b := (k.comp (y.pair x)).pair y
  exact (hg.tensor hf).change (polynomial_temperate a) (polynomial_temperate b)
    (fun p => Prod.ext (prod_left_cancel e p.2 p.1) rfl)

omit [MeasurableSpace L] [BorelSpace L] in
include C in
theorem rapid_product (f g : 𝓢(L, ℝ)) :
    Rapid (fun _ : Unit => 0)
      (fun _ (p : L × L) => g (e.product (-p.2,p.1)) * f p.2) :=
  rapid_kernel C (Rapid.unit f) (Rapid.unit g)

noncomputable def convS (C : CentralFiltration e c) (ν : Measure L) [IsAddHaarMeasure ν] (f g : 𝓢(L, ℝ)) : 𝓢(L, ℝ) :=
  ((rapid_product C f g).integral ν).schwartz ()

theorem convS_apply (f g : 𝓢(L, ℝ)) (x : L) :
    convS C ν f g x = ∫ y, g (e.product (-y,x)) * f y ∂ν := rfl

theorem convS_flip (D : Dilations G) (f g : 𝓢(L, ℝ)) (x : L) :
    convS C ν f g x = ∫ y, f (e.product (x,-y)) * g y ∂ν := by
  rw [convS_apply,integral_translate C ν D x]
  simp only [prod_flip]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

theorem reflect_convS (D : Dilations G) (f g : 𝓢(L, ℝ)) :
    reflectS (convS C ν f g) = convS C ν (reflectS g) (reflectS f) := by
  ext x
  change convS C ν f g (-x) = _
  rw [convS_flip C ν D,convS_apply,← integral_neg_eq_self (fun y =>
    f (e.product (-x,-y)) * g y) ν]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change f (e.product (-x,- -y)) * g (-y) = f (-e.product (-y,x)) * g (-y)
  rw [product_neg]

theorem convS_sub (f g h : 𝓢(L, ℝ)) :
    convS C ν f (g-h) = convS C ν f g - convS C ν f h := by
  ext x
  simp only [_root_.sub_apply,convS_apply,sub_mul]
  exact integral_sub ((rapid_product C f g).integrable ν () x)
    ((rapid_product C f h).integrable ν () x)

theorem convS_add (f g h : 𝓢(L, ℝ)) :
    convS C ν f (g+h) = convS C ν f g + convS C ν f h := by
  ext x
  simp only [add_apply,convS_apply,add_mul]
  exact integral_add ((rapid_product C f g).integrable ν () x)
    ((rapid_product C f h).integrable ν () x)

theorem convS_smul (t : ℝ) (f g : 𝓢(L, ℝ)) :
    convS C ν f (t • g) = t • convS C ν f g := by
  ext x
  simp only [convS_apply,smul_apply,smul_eq_mul,mul_assoc,integral_const_mul]

end QINilpotent.PaperI.Estimates
