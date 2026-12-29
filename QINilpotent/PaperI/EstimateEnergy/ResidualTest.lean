module

public import QINilpotent.PaperI.EstimateEnergy.Compression

/-! A centred test remains an ordinary high test when translated for the
convolution. All centres in the unit ball use the same compact set. -/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.Heat.Energy
open Set MeasureTheory Measure PaperII PaperII.Weak Module Filter Topology Metric
open scoped SchwartzMap

variable {G L : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] {e : ExpChart G L}
    [FiniteDimensional ℝ L] [IsTopologicalGroup G] {c : ℕ}
    (C : CentralFiltration e c)
    [MeasurableSpace L] (ν : Measure L) [BorelSpace L] [IsAddHaarMeasure ν]
    {φ : Kernel e} {m b : ℕ}

/-- The logarithms of the products of the inverse kernel support with the
observation ball. -/
noncomputable def residualBox (e : ExpChart G L) : Set L :=
  (fun p : L × L => e.product (-p.1,p.2)) '' (closedBall 0 1 ×ˢ closedBall 0 1)

omit [MeasurableSpace L] [BorelSpace L] in
include C in
theorem residualBox_compact : IsCompact (residualBox e) :=
  ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image
    (C.smooth.continuous.comp (continuous_fst.neg.prodMk continuous_snd))

include C in
theorem complex_translate (D : Dilations G) (x : L) (f : L → ℂ) :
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

theorem residual_window (D : Dilations G) (hs : Supported (closedBall 0 1) φ)
    (hc : Centred ν m φ) {x : L} (hx : x ∈ closedBall (0 : L) 1) {M : ℝ}
    (jet : JetBound b M (window C (asSchwartz φ) x)) :
    ∃ ψ : Kernel e, asSchwartz ψ = window C (asSchwartz φ) x ∧
      Supported (residualBox e) ψ ∧ Cancels ν m ψ ∧ SmallTest b M ψ := by
  let f := window C (asSchwartz φ) x
  have compact := residualBox_compact C
  have supp : tsupport (f : L → ℝ) ⊆ residualBox e := by
    refine closure_minimal ?_ compact.isClosed
    intro z hz
    have mem : e.product (x,-z) ∈ Function.support (value φ) := hz
    exact ⟨(e.product (x,-z),x),⟨hs (subset_closure mem),hx⟩,prod_flip e x z⟩
  have hf : HasCompactSupport (f : L → ℝ) :=
    compact.of_isClosed_subset (isClosed_tsupport _) supp
  let ψ : Kernel e := ofChart f f.smooth' hf (by simp)
  have he : value ψ = (f : L → ℝ) := funext fun _ => value_ofChart _ _ _ _
  refine ⟨ψ,?_,by rwa [Supported,he],?_,?_⟩
  · ext z
    rw [asSchwartz_apply,he]
  · intro p hp
    have h := hc 0 x true p hp
    have unit (z : L) : e.product (0,z) = z := by simp [ExpChart.product,e.zero]
    simp only [↓reduceIte,unit] at h
    rw [complex_translate C ν D x] at h
    simp only [prod_flip] at h
    rw [he]
    exact h
  · intro j hj z
    rw [he]
    exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by simp))).trans
      (jet j hj z)

end QINilpotent.PaperI.Estimates.Heat.Energy
