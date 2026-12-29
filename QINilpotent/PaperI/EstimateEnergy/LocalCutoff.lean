module

public import QINilpotent.PaperI.EstimateEnergy.LocalProduct
public import QINilpotent.PaperI.EstimateEnergy.TimeL2

/-!
# Localising the heat and gradient bounds

The cut-off is fixed before we choose the smooth function. Caccioppoli
on its support controls the spatial derivatives in the product rule.
The same result with a single spatial letter and zero time letter
controls an auxiliary derivative by the corresponding square.
-/
@[expose] public section
namespace QINilpotent.PaperI.Estimates.Heat.Energy
open Set MeasureTheory Measure PaperII PaperII.Weak
open scoped ContDiff

variable {G L V ι : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {δ : Dilations G} {d : ℕ}
    (Y : L) (I : Finset ι) (X : ι → L) {K U : Set G}
    [IsTopologicalGroup G] {χ f : G → ℝ}

theorem core_away (law : smoothLaw e) (hf : smooth e f) {z : G} (hz : z ∉ tsupport f) :
    coreSq e Y I X f z = 0 := by
  have ha (v : L) : field e v f z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hz (field_support law hf v h))
  have hb (v : L) : field e v (field e v f) z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h =>
      hz (field_support law hf v (field_support law (hf.field law v) v h)))
  simp [coreSq,heatRow,spatialSq,ha,hb,image_eq_zero_of_notMem_tsupport hz]

variable [FiniteDimensional ℝ L] (H : Stratified e δ i d)
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]

include H in
private theorem interior_integral (hU : IsCompact U) (hK : IsCompact K) (hu : U ⊆ interior K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {f : G → ℝ} {M : ℝ}, smooth e f →
      (∫ z in K, f z ^ 2 ∂μ) ≤ M^2 →
      (∫ z in K, heatRow e Y I X f z ^ 2 ∂μ) ≤ M^2 →
      (∫ z in U, coreSq e Y I X f z ∂μ) ≤ B*M^2 := by
  obtain ⟨C,hC,est⟩ := caccioppoli Y I X H μ hU hK hu
  refine ⟨C+3,by linarith,?_⟩
  intro f M hf h1 h2
  have le (g : G → ℝ) (hg : Continuous g) :
      (∫ z in U, g z ^ 2 ∂μ) ≤ ∫ z in K, g z ^ 2 ∂μ :=
    setIntegral_mono_set ((hg.pow 2).continuousOn.integrableOn_compact hK)
      (ae_of_all _ fun _ => sq_nonneg _) (Filter.Eventually.of_forall fun _ hz => interior_subset (hu hz))
  have hf' := hf.continuous
  have hg := heat_cont Y I X H.smooth hf
  unfold coreSq
  rw [integral_add,integral_add]
  · nlinarith only [est f hf,le f hf',le _ hg,h1,h2,
      mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ C),mul_nonneg (by linarith : 0 ≤ C) (sq_nonneg M),
      sq_nonneg M]
  · exact (hf'.pow 2).continuousOn.integrableOn_compact hU
  · exact (hg.pow 2).continuousOn.integrableOn_compact hU
  · exact ((hf'.pow 2).add (hg.pow 2)).continuousOn.integrableOn_compact hU
  · exact (spatial_cont I X H.smooth hf).continuousOn.integrableOn_compact hU

include H in
theorem cutoff_bound (hχ : smooth e χ) (hU : IsCompact U) (hK : IsCompact K)
    (hu : U ⊆ interior K) (h : tsupport χ ⊆ U) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {f : G → ℝ} {M : ℝ}, smooth e f → 0 ≤ M →
      (∫ z in K, f z ^ 2 ∂μ) ≤ M^2 →
      (∫ z in K, heatRow e Y I X f z ^ 2 ∂μ) ≤ M^2 →
      ∀ g : G → ℝ, Continuous g →
      (∀ z, g z ^ 2 ≤ coreSq e Y I X (fun x => χ x * f x) z) → realL2 μ g ≤ B*M := by
  obtain ⟨C,hC,est⟩ := interior_integral Y I X H μ hU hK hu
  obtain ⟨D,hD⟩ := hU.exists_bound_of_continuousOn (core_continuous Y I X H.smooth hχ).continuousOn
  refine ⟨√(12*|D| *C),by positivity,?_⟩
  intro f M hf hm hf' hh g hg bound
  have vanish (z) (hz : z ∉ U) : g z ^ 2 = 0 := by
    have le := (bound z).trans (core_product Y I X H.smooth hχ hf z)
    rw [core_away Y I X H.smooth hχ (fun ht => hz (h ht)),mul_zero,zero_mul] at le
    exact le.antisymm (sq_nonneg _)
  unfold realL2
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero vanish,← Real.sqrt_sq hm,← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∫ z in U, (12*|D|)*coreSq e Y I X f z ∂μ := by
      refine setIntegral_mono_on ((hg.pow 2).continuousOn.integrableOn_compact hU)
        ((continuous_const.mul (core_continuous Y I X H.smooth hf)).continuousOn.integrableOn_compact hU)
        hU.measurableSet ?_
      intro z hz
      exact ((bound z).trans (core_product Y I X H.smooth hχ hf z)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          ((Real.le_norm_self _).trans ((hD z hz).trans (le_abs_self _))) (by norm_num))
          (core_nonneg _ _ _ _ _ _))
    _ ≤ _ := by
      rw [integral_const_mul,mul_assoc (12*|D|)]
      exact mul_le_mul_of_nonneg_left (est hf hf' hh) (by positivity)

include H in
theorem cutoff_row (hχ : smooth e χ) (hU : IsCompact U) (hK : IsCompact K)
    (hu : U ⊆ interior K) (h : tsupport χ ⊆ U) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {f : G → ℝ} {M : ℝ}, smooth e f → 0 ≤ M →
      (∫ z in K, f z ^ 2 ∂μ) ≤ M^2 →
      (∫ z in K, heatRow e Y I X f z ^ 2 ∂μ) ≤ M^2 →
      let g := fun z => χ z * f z
      realL2 μ g ≤ B*M ∧ realL2 μ (heatRow e Y I X g) ≤ B*M ∧
        ∀ j ∈ I, realL2 μ (field e (X j) g) ≤ B*M := by
  obtain ⟨B,hB,est⟩ := cutoff_bound Y I X H μ hχ hU hK hu h
  refine ⟨B,hB,?_⟩
  intro f M hf hm hf' hh g
  have hg : smooth e g := ContDiff.mul hχ hf
  have le := est hf hm hf' hh
  have hs (z) : 0 ≤ spatialSq e I X g z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨le g hg.continuous (fun z => ?_),
    le _ (heat_cont Y I X H.smooth hg) (fun z => ?_),fun j hj =>
      le _ (hg.field H.smooth (X j)).continuous (fun z => ?_)⟩
  · exact (le_add_of_nonneg_right (sq_nonneg _)).trans (le_add_of_nonneg_right (hs z))
  · exact (le_add_of_nonneg_left (sq_nonneg _)).trans (le_add_of_nonneg_right (hs z))
  · apply le_trans _ (le_add_of_nonneg_left (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    exact Finset.single_le_sum (f := fun j => (field e (X j) g z)^2) (fun _ _ => sq_nonneg _) hj

end QINilpotent.PaperI.Estimates.Heat.Energy
