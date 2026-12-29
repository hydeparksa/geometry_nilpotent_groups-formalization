module

public import QINilpotent.PaperI.EstimateEnergy.Interchange
public import QINilpotent.PaperI.EstimateEnergy.TaylorKernel
public import QINilpotent.PaperI.EstimateEnergy.TimeRegular

/-!
# Testing a left convolution

The test seen by the distribution is the convolution of the reflected
kernel with the original test. A change of variables then places the
dilation inside the translated test.
-/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.Heat.Energy
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff SchwartzMap

universe u

variable {G L : Type u} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [FiniteDimensional ℝ L] [IsTopologicalGroup G] {c : ℕ}
    (C : CentralFiltration e c)
    [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsAddHaarMeasure ν]

/-- Testing the convolution against a compactly supported Schwartz function. -/
theorem interchange_leftSmooth (D : Dilations G) (W : 𝓢(L,ℝ) →L[ℝ] ℝ)
    (K χ : 𝓢(L,ℝ)) (hc : HasCompactSupport (χ : L → ℝ)) :
    (∫ y, leftSmooth C K W y * χ y ∂ν) = W (convS C ν (reflectS K) χ) := by
  let F (y : L) := χ y • window C K y
  have sm : ContDiff ℝ ∞ (fun p : L × L => F p.2 p.1) :=
    (χ.smooth'.comp contDiff_snd).mul (K.smooth'.comp
      (C.smooth.comp (contDiff_snd.prodMk contDiff_fst.neg)))
  have off (y : L) (hy : y ∉ tsupport (χ : L → ℝ)) : F y = 0 := by
    simp [F,image_eq_zero_of_notMem_tsupport hy]
  have hU (z : L) : convS C ν (reflectS K) χ z =
      ∫ y in tsupport (χ : L → ℝ), F y z ∂ν := by
    rw [convS_flip C ν D,setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun y hy => by rw [off y hy]; rfl)]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    change K (-e.product (z,-y)) * χ y = χ y * K (e.product (y,-z))
    rw [product_neg,neg_neg,mul_comm]
  rw [interchange (F := F) W hc (χ.continuous.smul (window_continuous C K)) sm hU,
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by rw [off y hy,map_zero])]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change _ = W (χ y • window C K y)
  rw [map_smul, smul_eq_mul, mul_comm]
  rfl

omit [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L] in
include C in
private theorem average_compact (A : GradedScale e) (η : Kernel e) {t : ℝ} (ht : 0 < t)
    (x : L) : HasCompactSupport (fun y => A.push ht (asSchwartz η) (e.product (-y,x))) := by
  let T (v : L) := e.product (x,-A.act t v)
  have hc := (value_compact η).isCompact.image (show Continuous T from
    C.smooth.continuous.comp (continuous_const.prodMk (A.act t).continuous.neg))
  apply hc.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ hc.isClosed
  intro y hy
  rw [Function.mem_support,A.push_apply,asSchwartz_apply] at hy
  refine ⟨_,subset_closure (Function.mem_support.mpr (right_ne_zero_of_mul hy)),?_⟩
  dsimp only [T]
  rw [A.inverse ht.ne',product_neg,neg_neg,prod_left_cancel]

variable [MeasurableSpace G] [BorelSpace G]

include C in
theorem scalarAverage_integral (D : Dilations G) (μ : Measure G) (hμ : μ = ν.map e.exp)
    (A : GradedScale e) (η : Kernel e) {t : ℝ} (ht : 0 < t) (f : L → ℝ) (x : L) :
    scalarAverage μ A t (OrthogonalAction.reflect η) (fun g => f (e.exp.symm g)) (e.exp x) =
      ∫ y, f y * A.push ht (asSchwartz η) (e.product (-y,x)) ∂ν := by
  rw [scalarAverage,hμ,e.exp.measurableEmbedding.integral_map,integral_translate C ν D x
    (fun y => f y * A.push ht (asSchwartz η) (e.product (-y,x)))]
  simp only [prod_flip]
  have eq := A.integral_push ν ht (asSchwartz η) (fun y => f (e.product (x,-y)))
  simp only [smul_eq_mul] at eq
  simp_rw [mul_comm (f _)]
  rw [eq,← integral_neg_eq_self (fun y => asSchwartz η y *
    f (e.product (x,-A.act t y))) ν]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change value (OrthogonalAction.reflect η) y * _ = _
  dsimp only
  rw [reflect_value,asSchwartz_apply,A.hom_exp,map_neg,neg_neg]
  rfl

/-- The averaged test is a Schwartz function. Testing it on the distribution
gives the scalar average of the smoothed function. -/
theorem interchange_scalarAverage (D : Dilations G) (μ : Measure G) (hμ : μ = ν.map e.exp)
    (A : GradedScale e) (W : 𝓢(L,ℝ) →L[ℝ] ℝ) (K η : Kernel e)
    {R t : ℝ} (hR : 0 < R) (ht : 0 < t) (x : L) :
    ∃ ψ : 𝓢(L,ℝ), (∀ z, ψ z = averaged ν (A.act R⁻¹) K (A.push ht (asSchwartz η)) x z) ∧
      scalarAverage μ A t (OrthogonalAction.reflect η)
        (fun g => leftSmooth C (A.push (inv_pos.mpr hR) (asSchwartz K)) W (e.exp.symm g))
        (e.exp x) = W ψ := by
  let k := A.push (inv_pos.mpr hR) (asSchwartz K)
  let g := A.push ht (asSchwartz η)
  let χ (y : L) := g (e.product (-y,x))
  have hs : ContDiff ℝ ∞ χ := g.smooth'.comp
    (C.smooth.comp (contDiff_id.neg.prodMk contDiff_const))
  have hc : HasCompactSupport χ := average_compact C A η ht x
  let φ := (Rapid.compact (fun _ : Unit => 0) hc hs).schwartz ()
  refine ⟨convS C ν (reflectS k) φ,?_,?_⟩
  · intro z
    rw [convS_apply,← integral_neg_eq_self (fun y => φ (e.product (-y,z)) *
      reflectS k y) ν]
    have eq := A.integral_push ν (inv_pos.mpr hR) (asSchwartz K)
      (fun y => g (e.product (-z, e.product (-y,x))))
    simp only [smul_eq_mul] at eq
    refine Eq.trans ?_ eq
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    change g (e.product (-e.product (- -y,z),x)) * k (- -y) = k y * _
    rw [neg_neg,product_neg,prod_assoc,mul_comm]
  · rw [scalarAverage_integral C ν D μ hμ A η ht (leftSmooth C k W)]
    exact interchange_leftSmooth C ν D W k φ hc

end QINilpotent.PaperI.Estimates.Heat.Energy
