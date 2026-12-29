module

public import QINilpotent.PaperII.Forms.Sides
public import QINilpotent.PaperII.Forms.LocalField

/-! Paper II, red:closed. Push the cycle through the graded differential
and contract with the fixed form. Changing variables introduces the
density of the image of Haar measure, supplied by bilip_density. -/
@[expose] public section
namespace QINilpotent.PaperII.Forms
open Module Filter Topology Weak
open scoped ContDiff
open MeasureTheory Measure Set
open NNReal

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    (H : Stratified e D i c)
    {n : ℕ}
    [FiniteDimensional ℝ L]
    {α : Form L n} {C : Chain L (n+1)} {F : G → G} {χ η : G → ℝ}
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ]
    [LocallyCompactSpace G] [IsIsometricSMul G G] [SecondCountableTopology G]
    [FiniteDimensional ℝ V] {q : ℕ}
    {B : G ≃ G} {K J : ℝ≥0} {w : G → ℝ}

noncomputable def targetField (B : G ≃ G) (w : G → ℝ) (C : Chain L (n+1)) (α : Form L n) (y : G) :=
  w y • b H (push (pansu e D B (B.symm y)) C) α

theorem target_regular (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm)
    (hw : HaarDensity μ B w) (C : Chain L (n+1)) (α : Form L n) :
    LocalField μ (targetField H B w C α) := by
  have h := (H.pansu_field μ hf.locallyLipschitz).precomp hi.continuous (inverse_quasi D μ hf hi)
  have hc : Continuous (fun A : L →L[ℝ] L => b H (push A C) α) :=
    H.first.toContinuousLinearMap.continuous.comp (smooth_target C α).continuous
  exact (hw.localField.pair (h.postcomp hc)).postcomp
    (continuous_fst.smul (continuous_snd : Continuous (@Prod.snd ℝ V)))

theorem target_divergence (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm)
    (hw : HaarDensity μ B w) (hC : Cycle e C) (hα : Closed e α)
    (wC : chainWeight e D (q+1) C) (wα : formWeight e D q α) :
    divFree μ e i (targetField H B w C α) := by
  intro η
  have hp : IsCompact (B ⁻¹' tsupport η.val) := by
    rw [← B.image_symm_eq_preimage]
    exact (test_compact η).isCompact.image hi.continuous
  let f (y : G) := gradient e η.val y (i (b H (push (pansu e D B (B.symm y)) C) α))
  have eq (y : G) : gradient e η.val y (i (targetField H B w C α y)) = w y • f y := by
    rw [targetField,map_smul,map_smul]
  simp_rw [eq]
  rw [hw.integral (bilip_embedding hf hi)]
  simpa only [f,B.symm_apply_apply] using target H μ hC hα wC wα hf.locallyLipschitz η hp

theorem red_closed (hf : LipschitzWith K B) (hi : LipschitzWith J B.symm) :
    ∃ w, HaarDensity μ B w ∧ ∀ {n q : ℕ} (C : Chain L (n+1)) (α : Form L n),
      Cycle e C → Closed e α → chainWeight e D (q+1) C → formWeight e D q α →
      LocalField μ (targetField H B w C α) ∧ divFree μ e i (targetField H B w C α) := by
  obtain ⟨w,hw⟩ := bilip_density D μ hf hi
  exact ⟨w,hw,fun C α hC hα wC wα => ⟨target_regular H μ hf hi hw C α,
    target_divergence H μ hf hi hw hC hα wC wα⟩⟩

end QINilpotent.PaperII.Forms
