module

public import QINilpotent.PaperII.Polynomial.Frame
public import Mathlib.MeasureTheory.Function.Jacobian

/-! Left translations in exponential coordinates have Jacobian one.
The derivative along the second variable is conjugated by dilations.
Its determinant is therefore constant along each ray in the product,
and every such ray limits on the identity. -/
@[expose] public section
namespace QINilpotent.PaperII.Weak
open Module MeasureTheory Measure Filter Topology Set Metric
open scoped ContDiff

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    (e : ExpChart G L) (D : Dilations G)

omit [FiniteDimensional ℝ L] in
theorem linear_injective {r : ℝ} (hr : 0 < r) : Function.Injective (D.linear e r) := by
  intro x y heq
  apply e.exp.injective
  apply (D.δ r).injective
  simpa only [D.linear_exp e hr] using congrArg e.exp heq

theorem det_linear_ne {r : ℝ} (hr : 0 < r) : (D.linear e r).det ≠ 0 := by
  change (D.linear e r).toLinearMap.det ≠ 0
  exact mt LinearMap.det_eq_zero_iff_ker_ne_bot.mp
    (not_not.mpr (LinearMap.ker_eq_bot.mpr (linear_injective e D hr)))

include D in
theorem det_left (h : ContDiff ℝ ∞ e.product) (x y : L) :
    (fderiv ℝ (fun z => e.product (x,z)) y).det = 1 := by
  let T (p : L × L) := fderiv ℝ (fun z => e.product (p.1,z)) p.2
  have ct : Continuous T := by
    have hh : ContDiff ℝ ∞ (Function.uncurry (fun p : L × L => fun z => e.product (p.1,z))) :=
      h.comp (contDiff_fst.fst.prodMk contDiff_snd)
    exact (hh.fderiv (n := ∞) contDiff_snd (by simp)).continuous
  have cd : Continuous (fun p => (T p).det) := ContinuousLinearMap.continuous_det.comp ct
  have hz : (T (0,0)).det = 1 := by
    have one : (fun z => e.product (0,z)) = id := by
      ext z
      simp [ExpChart.product,e.zero]
    dsimp only [T]
    rw [one,fderiv_id]
    exact LinearMap.det_id
  have t := (cd.tendsto (0,0)).comp ((shrink e D x).prodMk_nhds (shrink e D y))
  rw [hz] at t
  refine tendsto_nhds_unique tendsto_const_nhds (t.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with r hr
  let A := D.linear e r
  have df : ∀ a b, HasFDerivAt (fun z => e.product (a,z)) (T (a,b)) b := fun a b =>
    ((h.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) b).hasFDerivAt
  have eq := ((df (A x) (A y)).comp y A.hasFDerivAt).unique
    ((A.hasFDerivAt.comp y (df x y)).congr_of_eventuallyEq
      (Eventually.of_forall (product_dilate (D := D) e (show 0 < r from hr) x)))
  have ed := congrArg (fun B : L →L[ℝ] L => B.toLinearMap.det) eq
  rw [ContinuousLinearMap.toLinearMap_comp,ContinuousLinearMap.toLinearMap_comp,
    LinearMap.det_comp,LinearMap.det_comp,mul_comm A.toLinearMap.det] at ed
  exact mul_right_cancel₀ (det_linear_ne e D (show 0 < r from hr)) ed

variable [MeasurableSpace L] [BorelSpace L] (ν : Measure L) [IsAddHaarMeasure ν]

include D in
theorem map_left (h : ContDiff ℝ ∞ e.product) (x : L) :
    ν.map (fun y => e.product (x,y)) = ν := by
  let f := fun y => e.product (x,y)
  have df : Differentiable ℝ f :=
    (h.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have inj : Function.Injective f := fun y z hy => e.exp.injective <|
    mul_left_cancel <| e.exp.symm.injective hy
  have sur : Function.Surjective f := fun y =>
    ⟨e.exp.symm ((e.exp x)⁻¹ * e.exp y), by simp [f,ExpChart.product]⟩
  ext s hs
  rw [map_apply df.continuous.measurable hs]
  have eq := lintegral_image_eq_lintegral_abs_det_fderiv_mul (f := f)
    (f' := fderiv ℝ f) ν (df.continuous.measurable hs)
    (fun z _ => (df z).hasFDerivAt.hasFDerivWithinAt) inj.injOn (fun _ => 1)
  have hj : ∀ y, (fderiv ℝ f y).det = 1 := det_left e D h x
  simpa only [hj,abs_one,ENNReal.ofReal_one,one_mul,image_preimage_eq _ sur,
    setLIntegral_one] using eq.symm

end QINilpotent.PaperII.Weak
