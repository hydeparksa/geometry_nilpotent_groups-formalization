module

public import QINilpotent.PaperI.EstimateFlux.Straight

/-! The primitive of a test with m vanishing orders loses at most one
order. Interchanging the roles of the tests gives the two terms in
the divergence identity. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped ContDiff

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [FiniteDimensional ℝ L] [MeasurableSpace L] [BorelSpace L]
    (ν : Measure L) [IsAddHaarMeasure ν]
    {φ ψ : Kernel e} {p : L → ℂ} {m : ℕ}

theorem flux_pairing {f k : L → ℝ} (hf : ContDiff ℝ ∞ f) (cf : HasCompactSupport f)
    (hk : ContDiff ℝ ∞ k) (ck : HasCompactSupport k) (hp : Poly m p) (l : L →ₗ[ℝ] ℝ) :
    (∫ x, flux ν 0 f k l x • p x ∂ν) =
    ∫ y, k y • l (0-y) • (∫ x, straightAverage f x (0-y) • p x ∂ν) ∂ν := by
  let S := Icc (0 : ℝ) 1
  let T (z : (L × L) × ℝ) := z.1.1 - z.2 • (0-z.1.2)
  let K := T '' ((tsupport f ×ˢ tsupport k) ×ˢ S)
  have hK : IsCompact K := ((cf.isCompact.prod ck.isCompact).prod isCompact_Icc).image
    (continuous_fst.fst.sub (continuous_snd.smul (continuous_const.sub continuous_fst.snd)))
  let g (x y : L) := (k y * l (0-y) * straightAverage f x (0-y)) • p x
  have cg : Continuous (Function.uncurry g) :=
    (flux_smooth_pair hf hk 0 l).continuous.smul (hp.smooth.continuous.comp continuous_fst)
  have sg (x : L) (hx : x ∉ K) (y : L) (hy : y ∈ tsupport k) : g x y = 0 := by
    have av : straightAverage f x (0-y) = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro t ht
      apply image_eq_zero_of_notMem_tsupport
      intro h
      exact hx ⟨((x+t • (0-y),y),t),⟨⟨h,hy⟩,ht⟩,add_sub_cancel_right _ _⟩
    simp only [g,av,mul_zero,zero_smul]
  simp only [flux,← integral_smul_const]
  rw [compact_parameter_swap (μ := ν) (ν := ν) hK ck.isCompact cg sg,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport k)
      (f := fun y => k y • l (0-y) • (∫ x, straightAverage f x (0-y) • p x ∂ν))
      (fun y hy => by rw [image_eq_zero_of_notMem_tsupport hy,zero_smul])]
  apply setIntegral_congr_fun (isClosed_tsupport k).measurableSet
  intro y _
  simp only [g,mul_smul,integral_smul]

theorem flux_left (h : Cancels ν m φ) (ψ : Kernel e) (l : L →ₗ[ℝ] ℝ)
    (hp : Poly m p) :
    (∫ x, flux ν 0 (value φ) (value ψ) l x • p x ∂ν) = 0 := by
  rw [flux_pairing ν (value_smooth φ) (value_compact φ) (value_smooth ψ)
    (value_compact ψ) hp]
  have zero (y : L) : (∫ x, straightAverage (value φ) x (0-y) • p x ∂ν) = 0 := by
    rw [straight_pairing ν (value_smooth φ) (value_compact φ) hp]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t _
    apply h
    simpa only [add_comm (t • y),LinearMap.id_apply] using
      affine_poly hp (t • y) (LinearMap.id (M := L))
  simp only [zero,smul_zero,integral_zero]

theorem flux_right (φ : Kernel e) (h : Cancels ν (m+1) ψ) (l : L →ₗ[ℝ] ℝ)
    (hp : Poly m p) :
    (∫ x, flux ν 0 (value φ) (value ψ) l x • p x ∂ν) = 0 := by
  rw [flux_pairing ν (value_smooth φ) (value_compact φ) (value_smooth ψ)
    (value_compact ψ) hp]
  apply h
  have d := straight_poly ν (value_smooth φ) (value_compact φ) hp
  simpa only [zero_sub,map_neg,LinearMap.neg_apply] using Poly.mul (-l) d

end QINilpotent.PaperI.Estimates
