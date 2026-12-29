module

public import QINilpotent.PaperI.EstimateEnergy.TaylorKernel
public import QINilpotent.PaperI.EstimateEnergy.ResidualTest

/-! The two-sided moment conditions survive a second smoothing, even
though the smoothing kernel need not satisfy any moment conditions. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.Heat.Energy
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped SchwartzMap

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [FiniteDimensional ℝ L] [IsTopologicalGroup G] {c : ℕ}
    (C : CentralFiltration e c)

variable [MeasurableSpace L] (ν : Measure L) [BorelSpace L] [IsAddHaarMeasure ν]
    (D : Dilations G)

include C D in
theorem averaged_pair (T : L →L[ℝ] L) (K : Kernel e) (x : L)
    {g : L → ℝ} (hg : Continuous g) (sg : HasCompactSupport g)
    {p : L → ℂ} (hp : Continuous p) :
    (∫ z, averaged ν T K g x z • p z ∂ν) =
      ∫ w, g w • ∫ y, value K y • p (e.product (e.product (-T y,x),-w)) ∂ν ∂ν := by
  let a := fun y => e.product (-T y,x)
  have ca : Continuous a := C.smooth.continuous.comp (T.continuous.neg.prodMk continuous_const)
  let F (z y : L) := (value K y * g (e.product (-z,a y))) • p z
  let H (y w : L) := g w • (value K y • p (e.product (a y,-w)))
  have cv := (value_smooth K).continuous
  have cp := C.smooth.continuous
  have sc := (value_compact K).isCompact.prod sg.isCompact
  have intF : Integrable (Function.uncurry F) (ν.prod ν) := by
    have hc : Continuous (Function.uncurry F) := by
      unfold Function.uncurry F
      fun_prop
    apply hc.integrable_of_hasCompactSupport
    let B := fun p : L × L => (e.product (a p.1,-p.2),p.1)
    have cb : Continuous B := by unfold B; fun_prop
    apply HasCompactSupport.of_support_subset_isCompact (sc.image cb)
    rintro ⟨z,y⟩ h
    change (value K y * g (e.product (-z,a y))) • p z ≠ 0 at h
    refine ⟨(y,e.product (-z,a y)),⟨subset_tsupport _ (fun he => h (by simp [he])),
      subset_tsupport _ (fun he => h (by simp [he]))⟩,?_⟩
    simp [B,ExpChart.product,exp_neg]
  have intH : Integrable (Function.uncurry H) (ν.prod ν) := by
    have hc : Continuous (Function.uncurry H) := by
      unfold Function.uncurry H
      fun_prop
    apply hc.integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact sc
    rintro ⟨y,w⟩ h
    change g w • (value K y • p (e.product (a y,-w))) ≠ 0 at h
    exact ⟨subset_tsupport _ (fun he => h (by simp [he])),subset_tsupport _ (fun he => h (by simp [he]))⟩
  simp only [averaged,← integral_smul_const,← integral_smul]
  refine (integral_integral_swap (f := F) intF).trans (Eq.trans ?_ (integral_integral_swap (f := H) intH))
  apply integral_congr_ae
  filter_upwards with y
  rw [complex_translate C ν D (a y)]
  simp only [F,H,prod_flip,mul_smul,smul_comm (value K y)]

variable (A : GradedScale e) {R : ℝ} {K ψ : Kernel e} {m : ℕ}

omit [FiniteDimensional ℝ L] [IsTopologicalGroup G] [BorelSpace L] [IsAddHaarMeasure ν] in
private theorem dilated_pair (hr : 0 < R) (hK : Centred ν m K)
    (u v : L) (inv : Bool) {p : L → ℂ} (hp : Poly m p) :
    (∫ y, value K y • p (e.product (e.product
      (u,if inv then -A.act R⁻¹ y else A.act R⁻¹ y),v)) ∂ν) = 0 := by
  have pm : Poly m (fun u => p (A.act R⁻¹ u)) := by
    clear hK
    induction hp with
    | zero => exact .zero _
    | const => exact .const _ _
    | add _ _ h k => exact .add h k
    | mul l _ h => exact .mul (l.comp (A.act R⁻¹).toLinearMap) h
  have t := hK (A.act R u) (A.act R v) inv _ pm
  cases inv <;> simpa only [Bool.false_eq_true,↓reduceIte,A.product,A.cancel hr.ne',map_neg] using t

include C D in
theorem averaged_centred (hr : 0 < R) (hK : Centred ν m K)
    {g : L → ℝ} (hg : Continuous g) (sg : HasCompactSupport g) {x : L}
    (eq : value ψ = averaged ν (A.act R⁻¹) K g x) :
    Centred ν m ψ := by
  intro u v inv p hp
  let f (z : L) := p (e.product (e.product (u,if inv then -z else z),v))
  have cf : Continuous f := by
    have := hp.smooth.continuous
    have cp := C.smooth.continuous
    unfold f
    cases inv <;> simp only [Bool.false_eq_true,↓reduceIte] <;> fun_prop
  rw [eq]
  change (∫ z, averaged ν (A.act R⁻¹) K g x z • f z ∂ν) = 0
  rw [averaged_pair C ν D _ _ _ hg sg cf]
  apply integral_eq_zero_of_ae
  filter_upwards with w
  suffices (∫ y, value K y • f (e.product (e.product (-A.act R⁻¹ y,x),-w)) ∂ν) = 0 by
    rw [this,smul_zero]; rfl
  cases inv
  · simpa only [f,Bool.false_eq_true,↓reduceIte,prod_assoc] using
      dilated_pair ν A hr hK u (e.product (x,e.product (-w,v))) true hp
  · simpa only [f,Bool.false_eq_true,↓reduceIte,product_neg,neg_neg,prod_assoc] using
      dilated_pair ν A hr hK (e.product (u,e.product (w,-x))) v false hp

end QINilpotent.PaperI.Estimates.Heat.Energy
