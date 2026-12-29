module

public import QINilpotent.PaperII.Degree.Stability
public import QINilpotent.PaperII.Cofactor.Conclusion

/-! Exponential coordinates have Jacobian one in the left frame.
In particular the ordinary signed degree integral of a smoothing is
the pullback of a coefficient with equal input and output weight. -/
@[expose] public section
namespace QINilpotent.PaperII.Degree
open Module MeasureTheory Measure Filter Topology Set Metric Forms Weak
open scoped ContDiff
open Stratified

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    [FiniteDimensional ℝ L] {F : G → G}

def inChart (e : ExpChart G L) (F : G → G) : L → L := (e.exp.symm ∘ F) ∘ e.exp

omit [IsTopologicalGroup G] [FiniteDimensional ℝ L] in
theorem inChart_continuous (e : ExpChart G L) (h : Continuous F) : Continuous (inChart e F) :=
  (e.exp.symm.continuous.comp h).comp e.exp.continuous

include H in
theorem det_dexp (x : L) : (e.dexp x).det = 1 := by
  have eq : e.relative x = fun y => e.product (-x,y) := by
    funext y
    simp only [ExpChart.relative,ExpChart.product,e.neg]
  rw [ExpChart.dexp,eq,det_left e D H.smooth]

omit [FiniteDimensional ℝ L] in
theorem det_comp (A T : L →L[ℝ] L) : (A.comp T).det = A.det * T.det :=
  LinearMap.det_comp _ _

include H in
theorem det_chart (hF : smoothMap e F) (x : L) :
    (jacobian e F (e.exp x)).det = (fderiv ℝ (inChart e F) x).det := by
  have eq : (jacobian e F (e.exp x)).comp (e.dexp x) =
      (e.dexp (e.exp.symm (F (e.exp x)))).comp (fderiv ℝ (inChart e F) x) :=
    ContinuousLinearMap.ext (change_frame H hF x)
  have he := congrArg (fun A : L →L[ℝ] L => A.det) eq
  rwa [det_comp,det_comp,det_dexp H,det_dexp H,mul_one,one_mul] at he

noncomputable def density (χ η : G → ℝ) (p : G × G × (L →L[ℝ] L)) :=
  χ p.1 * (η p.2.1 * p.2.2.det)

omit [IsTopologicalGroup G] in
theorem density_weight (e : ExpChart G L) (D : Dilations G) (χ η : G → ℝ) (q : ℕ) :
    pullbackWeight e D q q (density (L := L) χ η) := by
  intro r hr A T ht x y
  have he := congrArg (fun P : L →L[ℝ] L => P.det)
    (show (D.linear e r).comp T = A.comp (D.linear e r) from ContinuousLinearMap.ext ht)
  rw [det_comp,det_comp,mul_comm A.det] at he
  simp only [density,mul_left_cancel₀ (det_linear_ne e D hr) he]

omit [IsTopologicalGroup G] [Group G] [FiniteDimensional ℝ L] in
theorem density_cont {χ η : G → ℝ} (hχ : Continuous χ) (hη : Continuous η) :
    Continuous (density (L := L) χ η) :=
  (hχ.comp continuous_fst).mul ((hη.comp continuous_snd.fst).mul
    (ContinuousLinearMap.continuous_det.comp continuous_snd.snd))

variable [MeasurableSpace G] [BorelSpace G] [MeasurableSpace L] [BorelSpace L] (μ : Measure G)

include H in
theorem integral_chart_eq (χ η : Kernel e) (hF : smoothMap e F) :
    chartIntegral (μ.map e.exp.symm) (value χ) (value η) (inChart e F) =
      ∫ x, smoothValue e (density χ.val η.val) F x ∂μ := by
  rw [integral_chart μ e]
  simp only [chartIntegral,value,smoothValue,density,det_chart H hF,inChart,Function.comp_apply,
    e.exp.apply_symm_apply]

end QINilpotent.PaperII.Degree
