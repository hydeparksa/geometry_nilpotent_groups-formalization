module

public import QINilpotent.PaperII.Contact.Lines
public import QINilpotent.PaperII.Kernel.Rescale
public import QINilpotent.PaperII.Weak.Integration
public import QINilpotent.PaperII.Volume.Haar

/-! Identification of the derivative along lines with the distributional
derivative. A compact set of base points has a common Lipschitz bound
in the time variable. Transferring the flow to the test accounts for
the minus sign. -/
@[expose] public section
namespace QINilpotent.PaperII.Stratified
open Module NNReal MeasureTheory Measure Filter Topology Metric Set
open scoped ContDiff
open Weak

variable {G L V Y : Type*} [Group G] [MetricSpace G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    [IsTopologicalGroup G] [IsIsometricSMul G G] (H : Stratified e D i c)
    [FiniteDimensional ℝ L] [LocallyCompactSpace G] {f : G → Y}

omit [NormedSpace ℝ Y] [LocallyCompactSpace G] in
include H in
theorem line_bound (v : V) (hf : LocallyLipschitz f) {S : Set G} (hS : IsCompact S) :
    ∃ B, ∀ x ∈ S, LipschitzOnWith B (along e (i v) f x) (closedBall 0 1) := by
  let m := fun p : G × ℝ => p.1 * e.exp (p.2 • i v)
  have cm : Continuous m :=
    continuous_fst.mul (e.exp.continuous.comp (continuous_snd.smul continuous_const))
  obtain ⟨K,hK⟩ := hf.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    ((hS.prod (isCompact_closedBall (0 : ℝ) 1)).image cm)
  obtain ⟨J,hJ⟩ := path_lip H.horizontal 1 v
  have eq : path H.horizontal 1 v = fun t : ℝ => e.exp (t • i v) := by
    funext t
    change 1 * e.exp (i (t • v)) = _
    rw [one_mul,i.map_smul]
  rw [eq] at hJ
  refine ⟨K*J,fun x hx => LipschitzOnWith.of_dist_le_mul fun s hs t ht => ?_⟩
  have mem {u : ℝ} (hu : u ∈ closedBall (0 : ℝ) 1) :
      x * e.exp (u • i v) ∈ m '' (S ×ˢ closedBall 0 1) := ⟨(x,u),⟨hx,hu⟩,rfl⟩
  refine (hK.dist_le_mul _ (mem hs) _ (mem ht)).trans ?_
  rw [dist_mul_left,NNReal.coe_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hJ.dist_le_mul s t) K.coe_nonneg

variable [FiniteDimensional ℝ Y] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    (μ : Measure G) [IsHaarMeasure μ]

include H in
theorem slope_integral (v : V) (hf : LocallyLipschitz f) (φ : Kernel e) :
    Integrable (fun x => φ.val x • slope e (i v) f x) μ ∧
    HasDerivAt (fun t => ∫ x, φ.val x • along e (i v) f x t ∂μ)
      (∫ x, φ.val x • slope e (i v) f x ∂μ) 0 := by
  obtain ⟨K,bd⟩ := H.line_bound v hf (test_compact φ)
  let bound := fun x => ‖φ.val x‖ * (K : ℝ)
  have cb (t : ℝ) : Continuous (fun x => φ.val x • along e (i v) f x t) :=
    (test_cont φ).smul (hf.continuous.comp (continuous_id.mul continuous_const))
  have bi : Integrable bound μ :=
    (((test_cont φ).integrable_of_hasCompactSupport (test_compact φ)).norm.mul_const _)
  have sm := (test_cont φ).stronglyMeasurable.smul (slope_measurable e (i v) hf.continuous)
  refine hasDerivAt_integral_of_dominated_loc_of_lip (F := fun t x => φ.val x • along e (i v) f x t)
    (closedBall_mem_nhds 0 zero_lt_one) (Eventually.of_forall fun t => (cb t).aestronglyMeasurable)
    ((cb 0).integrable_of_hasCompactSupport (test_compact φ).smul_right)
    sm.aestronglyMeasurable (Eventually.of_forall fun x => ?_) bi
    ((H.slope_ae μ v hf).mono fun x d => d.const_smul (φ.val x))
  apply LipschitzOnWith.of_dist_le_mul
  intro s hs t ht
  rw [dist_smul₀,Real.coe_nnabs,abs_of_nonneg (show 0 ≤ bound x by unfold bound; positivity)]
  unfold bound
  rw [mul_assoc]
  by_cases hx : x ∈ tsupport φ.val
  · exact mul_le_mul_of_nonneg_left ((bd x hx).dist_le_mul s hs t ht) (norm_nonneg _)
  · simp [image_eq_zero_of_notMem_tsupport hx]

include H in
theorem slope_ibp (v : V) (hf : LocallyLipschitz f) (φ : Kernel e) :
    (∫ x, φ.val x • slope e (i v) f x ∂μ) =
      -(∫ x, field e (i v) φ.val x • f x ∂μ) := by
  let : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  have := haar_right e D μ H.smooth
  have law : smoothLaw e := H.smooth
  have eq (s : ℝ) : (∫ x, (Weak.shift law (i v) s φ).val x • f x ∂μ) =
      ∫ x, φ.val x • along e (i v) f x s ∂μ := by
    simpa only [shift_val,undo,along] using
      (integral_mul_right_eq_self (μ := μ) (fun x => (Weak.shift law (i v) s φ).val x • f x)
        (e.exp (s • i v))).symm
  have h := moving_vector μ law ⟨f,hf.continuous⟩ (i v) φ 0
  simp only [ContinuousMap.coe_mk,eq,shift_zero,testField_val,neg_smul,integral_neg] at h
  exact (H.slope_integral μ v hf φ).2.unique h

end QINilpotent.PaperII.Stratified
