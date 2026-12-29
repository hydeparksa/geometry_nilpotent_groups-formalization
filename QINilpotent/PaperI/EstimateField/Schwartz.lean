module

public import QINilpotent.PaperI.EstimateWeight.Push
public import QINilpotent.PaperI.EstimateFlux.Right
public import QINilpotent.PaperII.ChartPolynomial.Frame

/-! Left invariant fields on Schwartz space, and their reflected fields.
The latter differentiate along left multiplication by exp(−tv). -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff SchwartzMap

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [FiniteDimensional ℝ L] [IsTopologicalGroup G] {c : ℕ}
    (C : CentralFiltration e c)

noncomputable def leftS (v : L) : 𝓢(L, ℝ) →L[ℝ] 𝓢(L, ℝ) :=
  (SchwartzMap.bilinLeftCLM ((ContinuousLinearMap.apply ℝ ℝ).flip)
    (polynomial_temperate (ChartPolynomial.psi C v))).comp (SchwartzMap.fderivCLM ℝ L ℝ)

theorem leftS_apply (v : L) (f : 𝓢(L, ℝ)) (x : L) :
    leftS C v f x = fderiv ℝ f x (e.psi x v) := by
  simp only [leftS,ContinuousLinearMap.comp_apply,SchwartzMap.bilinLeftCLM_apply,
    SchwartzMap.fderivCLM_apply]
  rfl

theorem leftS_eq (v : L) (f : 𝓢(L, ℝ)) (x : L) :
    leftS C v f x = leftDeriv e v f x := by
  have t := ChartPolynomial.gradient_exp C.smooth (chart_smooth e f.smooth') x v
  have eq : (f.toFun ∘ e.exp.symm) ∘ e.exp = f.toFun := by ext; simp
  rw [eq] at t
  exact (leftS_apply C v f x).trans t.symm

theorem leftS_test (v : L) (φ : Kernel e) :
    leftS C v (asSchwartz φ) = asSchwartz (testField C.smooth univ v φ) := by
  ext x
  rw [leftS_eq]
  exact left_value C.smooth v x φ

theorem leftS_at (v : L) (f : 𝓢(L, ℝ)) (x : L) :
    HasDerivAt (fun t : ℝ => f (e.product (x,t • v))) (leftS C v f x) 0 := by
  rw [leftS_eq]
  exact left_at C.smooth f.smooth' v x

theorem leftS_smul (v : L) (t : ℝ) (f : 𝓢(L, ℝ)) :
    leftS C (t • v) f = t • leftS C v f := by
  ext x
  change _ = t • leftS C v f x
  rw [leftS_apply,leftS_apply,map_smul,map_smul]

theorem leftS_add (v w : L) (f : 𝓢(L, ℝ)) :
    leftS C (v+w) f = leftS C v f + leftS C w f := by
  ext x
  change _ = leftS C v f x + leftS C w f x
  rw [leftS_apply,leftS_apply,leftS_apply,map_add,map_add]

noncomputable def reflectS : 𝓢(L, ℝ) →L[ℝ] 𝓢(L, ℝ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℝ (ContinuousLinearEquiv.neg ℝ)

omit [FiniteDimensional ℝ L] in
theorem reflectS_test (φ : Kernel e) : reflectS (asSchwartz φ) =
    asSchwartz (OrthogonalAction.reflect φ) := by
  ext x
  exact (reflect_value φ x).symm

noncomputable def rightS (v : L) : 𝓢(L, ℝ) →L[ℝ] 𝓢(L, ℝ) :=
  reflectS.comp ((leftS C v).comp reflectS)

theorem rightS_test (v : L) (φ : Kernel e) :
    rightS C v (asSchwartz φ) = asSchwartz (OrthogonalAction.diff C.smooth v φ) := by
  rw [rightS,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    reflectS_test,leftS_test,reflectS_test]
  rfl

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] in
theorem product_neg (e : ExpChart G L) (x y : L) :
    -e.product (x,y) = e.product (-y,-x) := by
  apply e.exp.injective
  simp only [ExpChart.product,exp_neg,e.exp.apply_symm_apply,mul_inv_rev]

theorem rightS_at (v : L) (f : 𝓢(L, ℝ)) (x : L) :
    HasDerivAt (fun t : ℝ => f (e.product (-(t • v),x))) (rightS C v f x) 0 := by
  have h := leftS_at C v (reflectS f) (-x)
  change HasDerivAt (fun t : ℝ => f (-e.product (-x,t • v))) (rightS C v f x) 0 at h
  simp only [product_neg,neg_neg] at h
  exact h

end QINilpotent.PaperI.Estimates
