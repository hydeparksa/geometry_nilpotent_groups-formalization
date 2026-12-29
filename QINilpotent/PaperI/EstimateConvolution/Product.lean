module

public import QINilpotent.PaperI.EstimateField.Change
public import QINilpotent.PaperI.EstimateRapid.Tensor
public import QINilpotent.PaperI.EstimateRapid.Integral
public import QINilpotent.PaperII.Volume.Jacobian

/-! Product and translation identities in the logarithmic chart. Haar
invariance was proved in Paper II for the unit dilations. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff SchwartzMap

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}

theorem prod_assoc (e : ExpChart G L) (x y z : L) :
    e.product (e.product (x,y),z) = e.product (x,e.product (y,z)) := by
  simp [ExpChart.product,mul_assoc]

theorem prod_left_cancel (e : ExpChart G L) (x y : L) :
    e.product (x,e.product (-x,y)) = y := by
  simp [ExpChart.product,exp_neg]

theorem prod_right_cancel (e : ExpChart G L) (x y : L) :
    e.product (e.product (y,-x),x) = y := by
  simp [ExpChart.product,exp_neg]

theorem prod_flip (e : ExpChart G L) (x y : L) :
    e.product (-e.product (x,-y),x) = y := by
  simp [ExpChart.product,exp_neg]

/-- On the large scales the translation is on the left, while near the
origin it is on the right. -/
noncomputable def move (e : ExpChart G L) (left : Bool) (x y : L) :=
  if left then e.product (y,x) else e.product (x,y)

theorem move_cancel (left : Bool) (x y : L) :
    move e left (move e left x (-y)) y = x := by
  cases left
  · exact prod_right_cancel e y x
  · exact prod_left_cancel e y x

variable [FiniteDimensional ℝ L] [IsTopologicalGroup G] {c : ℕ} (C : CentralFiltration e c)

include C in
theorem move_polynomial (left : Bool) {E : Type*} [AddCommGroup E] [Module ℝ E]
    {x y : E → L} (px : PolynomialMap x) (py : PolynomialMap y) :
    PolynomialMap (fun t => move e left (x t) (y t)) := by
  cases left
  · exact (Integration.product C).comp (px.pair py)
  · exact (Integration.product C).comp (py.pair px)

variable [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsAddHaarMeasure ν]

include C in
theorem integral_translate (D : Dilations G) (x : L) (f : L → ℝ) :
    (∫ y, f y ∂ν) = ∫ y, f (e.product (x,-y)) ∂ν := by
  have eq := integral_image_eq_integral_abs_det_fderiv_smul (f := fun z => e.product (x,z))
    (f' := fderiv ℝ (fun z => e.product (x,z))) ν MeasurableSet.univ
    (fun z _ => ((C.smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable
      (by simp) z).hasFDerivAt.hasFDerivWithinAt)
    (show Function.Injective (fun y => e.product (x,y)) from
      Function.LeftInverse.injective (g := fun y => e.product (-x,y))
        (fun y => by simpa using prod_left_cancel e (-x) y)).injOn f
  have sur : Function.Surjective (fun y => e.product (x,y)) :=
    fun y => ⟨_,prod_left_cancel e x y⟩
  rw [image_univ,sur.range_eq,setIntegral_univ,setIntegral_univ] at eq
  refine eq.trans ?_
  simp only [det_left e D C.smooth x,abs_one,one_smul]
  exact (integral_neg_eq_self (fun z => f (e.product (x,z))) ν).symm

end QINilpotent.PaperI.Estimates
