module

public import QINilpotent.PaperII.JetComparison.Origin

/-! On the fixed window one may measure the input difference by
relative logarithms. We compare with any baseline taking its values
in the prescribed ball. -/
@[expose] public section
namespace QINilpotent.PaperII.Energy
open Module NNReal MeasureTheory Measure Filter Topology Metric Set Degree
open scoped ContDiff

variable {G L V : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup L] [NormedSpace ℝ L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {e : ExpChart G L} {i : V →ₗ[ℝ] L} {D : Dilations G} {c : ℕ}
    [FiniteDimensional ℝ L] [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [IsHaarMeasure μ]
    (φ : Mollifier e μ) (H : Stratified e D i c) {F : G → G} {r s : ℝ}
    [LocallyCompactSpace G] [IsIsometricSMul G G] {K : ℝ≥0} {B : G ≃ G}

def logDiff (e : ExpChart G L) (Y F : G → G) (y : G) := e.exp.symm ((Y y)⁻¹ * F y)

omit [FiniteDimensional ℝ L] [MeasurableSpace G] [BorelSpace G] [IsIsometricSMul G G]
  [LocallyCompactSpace G] in
theorem logDiff_cont (e : ExpChart G L) {Y : G → G} (hy : Continuous Y) (hf : Continuous F) :
    Continuous (logDiff e Y F) := e.exp.symm.continuous.comp (hy.inv.mul hf)

omit [MeasurableSpace G] [BorelSpace G] [IsIsometricSMul G G] in
include H in
theorem relative_compact (R : ℝ) {S : ℝ} (hs : 0 ≤ S) :
    ∃ (U : Set G) (C : ℝ), IsCompact U ∧ 0 ≤ C ∧ ∀ x y : G,
      dist x 1 ≤ R → ‖e.exp.symm (x⁻¹*y)‖ ≤ S →
      x ∈ U ∧ y ∈ U ∧ dist (e.exp.symm y) (e.exp.symm x) ≤ C * ‖e.exp.symm (x⁻¹*y)‖ := by
  let Q := e.exp.symm '' closedBall (1 : G) R
  let W := Q ×ˢ closedBall (0 : L) S
  have hw : IsCompact W :=
    ((compact_ball_one D R).image e.exp.symm.continuous).prod (isCompact_closedBall _ _)
  obtain ⟨C,hC⟩ := (H.smooth.of_le (m := 1) (by simp)).locallyLipschitz.locallyLipschitzOn
    |>.exists_lipschitzOnWith_of_compact hw
  refine ⟨(e.exp ∘ e.product) '' W,C,hw.image (e.exp.continuous.comp H.smooth.continuous),
    C.coe_nonneg,fun x y hx hy => ?_⟩
  have m : e.exp.symm x ∈ Q := mem_image_of_mem _ (mem_closedBall.mpr hx)
  have p : (e.exp.symm x,0) ∈ W := ⟨m,mem_closedBall_self hs⟩
  have q : (e.exp.symm x,e.exp.symm (x⁻¹*y)) ∈ W := ⟨m,mem_closedBall_zero_iff.mpr hy⟩
  refine ⟨⟨_,p,by simp [ExpChart.product,e.zero]⟩,⟨_,q,by simp [ExpChart.product]⟩,?_⟩
  simpa only [ExpChart.product,e.exp.apply_symm_apply,e.zero,mul_one,mul_inv_cancel_left,
    Prod.dist_eq,dist_self,dist_zero_right,max_eq_right (norm_nonneg _)] using hC.dist_le_mul _ q _ p

omit [IsIsometricSMul G G] in
theorem origin_window {W : Set G} (hc : IsCompact W) (hw : φ.window D {0} W)
    {R S : ℝ} (sub : W ⊆ ball (1 : G) R) (hs : 0 ≤ S) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ F Y : G → G, Continuous F → Continuous Y →
      (∀ y ∈ ball (1 : G) R, dist (Y y) 1 ≤ R) →
      (∀ y ∈ ball (1 : G) R, ‖logDiff e Y F y‖ ≤ S) →
      ‖origin φ H F‖ ≤ B ∧ dist (origin φ H F) (origin φ H Y)^2 ≤
        C * ∫ y in ball (1 : G) R, ‖logDiff e Y F y‖^2 ∂μ := by
  obtain ⟨U,P,hu,hp,h⟩ := relative_compact H R hs
  obtain ⟨B,C,hb,hc',b⟩ := origin_compare φ H hw hc hu
  refine ⟨B,(C*P)^2 * μ.real W,hb,by positivity,fun F Y hf hy my mf => ?_⟩
  have z (y : G) (h' : y ∈ W) := h (Y y) (F y) (my y (sub h')) (mf y (sub h'))
  obtain ⟨bound,diff⟩ := b F hf (fun y hy => (z y hy).2.1)
  have cf := (logDiff_cont e hy hf).norm
  refine ⟨bound,?_⟩
  have d := diff Y hy (fun y hy => (z y hy).1)
  have cmp := setIntegral_mono_on
    (((e.exp.symm.continuous.comp hf).dist (e.exp.symm.continuous.comp hy)).continuousOn.integrableOn_compact (μ := μ) hc)
    (((continuous_const (y := P)).mul cf).continuousOn.integrableOn_compact hc)
    hc.measurableSet (fun y hy => (z y hy).2.2)
  simp only [Pi.mul_apply,Function.comp_apply] at cmp
  rw [integral_const_mul] at cmp
  refine (pow_le_pow_left₀ dist_nonneg
    (d.trans (mul_le_mul_of_nonneg_left cmp hc')) 2).trans ?_
  rw [← mul_assoc,mul_pow,mul_assoc]
  refine mul_le_mul_of_nonneg_left ((window_sq (μ := μ) hc cf).trans ?_) (sq_nonneg _)
  exact mul_le_mul_of_nonneg_left (integral_mono_measure (restrict_mono sub le_rfl)
    (Eventually.of_forall fun _ => sq_nonneg _) (((cf.pow 2).continuousOn.integrableOn_compact
      (compact_ball_one D R)).mono_set ball_subset_closedBall)) measureReal_nonneg

def Window (φ : Mollifier e μ) (D : Dilations G) (R : ℝ) :=
  ∃ W : Set G, IsCompact W ∧ φ.window D {0} W ∧ W ⊆ ball (1 : G) R

omit [IsIsometricSMul G G] [LocallyCompactSpace G] [BorelSpace G] [IsHaarMeasure μ] in
include H in
theorem window_exists : ∃ R : ℝ, 1 ≤ R ∧ Window φ D R := by
  obtain ⟨W,hc,hw⟩ := φ.exists_window H (isCompact_singleton (x := (0 : ℝ × L)))
  obtain ⟨R,hr⟩ := hc.isBounded.subset_ball 1
  exact ⟨max 1 R,le_max_left _ _,W,hc,hw,hr.trans (ball_subset_ball (le_max_right _ _))⟩

end QINilpotent.PaperII.Energy
