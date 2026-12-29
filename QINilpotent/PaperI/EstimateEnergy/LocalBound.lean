module

public import QINilpotent.PaperI.EstimateEnergy.Local
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Interior control of spatial derivatives

Take a cut-off equal to one on the smaller compact set. Its formal heat
adjoint has a fixed upper bound on the larger one. Only the two local
square integrals of the function and of its heat row enter the estimate.
-/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.Heat.Energy
open Set MeasureTheory Measure PaperII PaperII.Weak
open scoped ContDiff

variable {G L V ι : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {δ : Dilations G} {c : ℕ}
    (Y : L) (I : Finset ι) (X : ι → L) {K U : Set G}

theorem cutoff (e : ExpChart G L) (hU : IsCompact U) (hK : IsCompact K)
    (hu : U ⊆ interior K) :
    ∃ ψ : G → ℝ, smooth e ψ ∧ tsupport ψ ⊆ K ∧
      (∀ z, ψ z ∈ Icc (0:ℝ) 1) ∧ (∀ z ∈ U, ψ z = 1) := by
  obtain ⟨p,hp,rp,sp,one⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤)
    (isOpen_interior.preimage e.exp.continuous) (hU.isClosed.preimage e.exp.continuous)
    (preimage_mono hu)
  refine ⟨p ∘ e.exp.symm,?_,?_,fun z => rp (mem_range_self _),?_⟩
  · simpa only [smooth,Function.comp_def,e.exp.symm_apply_apply] using hp
  · refine closure_minimal ?_ hK.isClosed
    intro z hz
    have hz' : e.exp.symm z ∈ Function.support p := hz
    rw [sp,mem_preimage,e.exp.apply_symm_apply] at hz'
    exact interior_subset hz'
  · intro z hz
    exact (one _).mp (by simpa using hz)

private theorem local_ineq {a b d p C : ℝ} (hd : d ≤ C) (hp : p ∈ Icc (0:ℝ) 1) :
    a^2*d - 2*p*a*b ≤ (C+1)*a^2 + b^2 := by
  have hh := mul_le_mul_of_nonneg_left (pow_le_one₀ hp.1 hp.2 (n := 2)) (sq_nonneg a)
  nlinarith [sq_nonneg (p*a+b),mul_le_mul_of_nonneg_left hd (sq_nonneg a)]

variable [IsTopologicalGroup G] (H : Stratified e δ i c)
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]

include H in
theorem caccioppoli (hU : IsCompact U) (hK : IsCompact K) (hu : U ⊆ interior K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ f : G → ℝ, smooth e f →
      2 * (∫ z in U, spatialSq e I X f z ∂μ) ≤
        C * (∫ z in K, f z ^ 2 ∂μ) + ∫ z in K, heatRow e Y I X f z ^ 2 ∂μ := by
  obtain ⟨ψ,hψ,h,hr,one⟩ := cutoff e hU hK hu
  have ht := heat_cont (-Y) I X H.smooth hψ
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn ht.continuousOn
  refine ⟨|C|+1,le_add_of_nonneg_left (abs_nonneg _),fun f hf => ?_⟩
  have sf := spatial_cont I X H.smooth hf
  have tf := heat_cont Y I X H.smooth hf
  have w : IntegrableOn (fun z => ψ z * spatialSq e I X f z) K μ :=
    (hψ.continuous.mul sf).continuousOn.integrableOn_compact hK
  have sub : (∫ z in U, spatialSq e I X f z ∂μ) ≤
      ∫ z in K, ψ z * spatialSq e I X f z ∂μ := by
    refine le_trans (le_of_eq (setIntegral_congr_fun hU.measurableSet ?_))
      (setIntegral_mono_set w ?_ (Filter.Eventually.of_forall (fun _ hz => interior_subset (hu hz))))
    · intro z hz
      simp only [one z hz,one_mul]
    · exact ae_of_all _ fun z => mul_nonneg (hr z).1 (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  apply (mul_le_mul_of_nonneg_left sub (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [energy_identity Y I X H μ hK hf hψ h,← integral_const_mul,← integral_add]
  · refine setIntegral_mono_on ?_ ?_ hK.measurableSet
      (fun z hz => local_ineq ((Real.le_norm_self _).trans ((hC z hz).trans (le_abs_self _))) (hr z))
    · exact (((hf.continuous.pow 2).mul ht).sub
        (((continuous_const.mul hψ.continuous).mul hf.continuous).mul tf)).continuousOn.integrableOn_compact hK
    · exact ((continuous_const.mul (hf.continuous.pow 2)).add
        (tf.pow 2)).continuousOn.integrableOn_compact hK
  · exact (continuous_const.mul (hf.continuous.pow 2)).continuousOn.integrableOn_compact hK
  · exact (tf.pow 2).continuousOn.integrableOn_compact hK

end QINilpotent.PaperI.Estimates.Heat.Energy
